import Rule30.DoubleRelayBobbinEightGrow

/-! At the penultimate command of each nonempty step, the actual two
remaining head bits are 10 for odd and 01 for even. Both cases have
exactly the same program phase. The older output word is undisturbed
by the optional last append. -/
namespace Rule30.DoubleRelay.Bobbin.Eight
open ForwardLoom.Bobbin (copies)
open HiddenTile.Ivy.Fifo (Word line config tick takeOne table cursor)
set_option Elab.async false

def parity (n : Nat) : Bool := decide (n%2=1)
def lastPair (n : Nat) : Word := [parity n,!parity n]
def older (s : Table) (m : Nat) : Word :=
  input ((if m%2=0 then s.a else s.b+s.c)*(m/2))
def pin (s : Table) (n k : Nat) := clock s n k + (16*value s n k-2)

private theorem suffix (n : Nat) (h : 0<n) :
    ∃x,x++lastPair n=choice n ∧ x.length=4*n-2 := by
  have g : ∃x,x++lastPair n=choice n := by
    by_cases a : n%2=0
    · have q : n/2=n/2-1+1 := by omega
      refine ⟨copies (U++V) (n/2-1)++[false,false,true,false,false,false],?_⟩
      rw [choice,if_pos a,List.append_nil,q,copies.back,List.append_assoc]
      rw [lastPair,parity,a]
      rfl
    refine ⟨copies (U++V) (n/2)++[false,false],?_⟩
    rw [choice,if_neg a,List.append_assoc,lastPair,parity,show n%2=1 by omega]
    rfl
  obtain ⟨x,e⟩ := g
  refine ⟨x,e,?_⟩
  have l := choice.length n
  rw [←e,List.length_append,show (lastPair n).length=2 from rfl] at l
  omega

private theorem raw (s : Table) (n : Nat) (h : 0<n) :
    ∃y,queue s n (16*n-2)=parity n :: (!parity n) :: y := by
  obtain ⟨x,e,l⟩ := suffix n h
  change ∃y,(iterateSource CTS.next (start s n) _).tape=_
  rw [show 16*n-2=12*n+x.length by omega,Code.plus,secondAt,←e]
  exact ⟨_,congrArg CTS.Config.tape (Code.passBy (p:=program s) (phase n) x (lastPair n))⟩

theorem full (s : Table) (n : Nat) :
    input (next s n)=older s n++(if parity n then input s.b else []) := by
  rw [older,parity,next]
  split
  · rw [if_neg (by simp;omega),List.append_nil]
  rw [if_pos (by simp;omega),input.append]

theorem aligned (s : Table) (n k : Nat) : clock s n k%8=0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [clock];omega

theorem boundary (s : Table) (n k : Nat) (h : 0<value s n k) :
    pin s n k+2=clock s n (k+1) ∧ pin s n k%8=6 := by
  have := aligned s n k
  rw [pin,clock]
  omega

theorem rules (s : Table) (t : Nat) (e : t%8=6) :
    table (program s) t=input s.b ∧ table (program s) (t+1)=[] := by
  have h : cursor (program s) t=(6:Fin 8) := by apply Fin.ext;exact e
  have g : cursor (program s) (t+1)=(7:Fin 8) := by apply Fin.ext;change (t+1)%8=7;omega
  rw [table,table,h,g]
  exact ⟨rfl,rfl⟩

theorem switch (s : Table) (n k : Nat) (h : 0<value s n k) :
    let t := pin s n k
    let b := decision s n k
    let w := older s (value s n k)
    queue s n t=b :: (!b) :: w ∧
    queue s n (t+1)=(!b) :: (w++(if b then input s.b else [])) ∧
    queue s n (t+2)=w++(if b then input s.b else []) := by
  dsimp only
  obtain ⟨y,g⟩ := raw s _ h
  have z : queue s n (pin s n k)=decision s n k :: (!decision s n k) :: y := by
    rw [pin,shiftQueue];exact g
  obtain ⟨a,b⟩ := boundary s n k h
  obtain ⟨c,d⟩ := rules s _ b
  have x : queue s n (pin s n k+1)=
      (!decision s n k) :: (y++(if decision s n k then input s.b else [])) := by
    rw [queue,tick,←queue,z,c]
    cases decision s n k <;> simp [takeOne]
  have r : queue s n (pin s n k+2)=y++(if decision s n k then input s.b else []) := by
    rw [queue,tick,←queue,x,d]
    simp [takeOne]
  have o : y=older s (value s n k) := by
    have e := r
    rw [a,contents,value,full] at e
    exact List.append_cancel_right e.symm
  subst y
  exact ⟨z,x,r⟩

end Rule30.DoubleRelay.Bobbin.Eight
