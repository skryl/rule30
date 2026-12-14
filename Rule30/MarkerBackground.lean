import Rule30.MarkerTurn

namespace Rule30.Marker
open Motion RightMemory
open FastReturn (Agree)

def plain := RightMemory.seed false
def base : Tape := fun i => col i 0

theorem plain_ready : Ready plain 0 false := by
  apply RightMemory.start
  · intro n
    rw [plain,RightMemory.seed,if_pos (by omega)]
    congr 1
    omega
  intro i lo hi
  rw [plain,RightMemory.seed,Int.zero_add,if_neg (by omega)]

private theorem pull {x : Row} {j : Int} {v : Tape} {q : Bool×Bool}
    (h : Left (step x) j v) (a : x j=q.1) (b : x j=false → x (j+1)=q.2) :
    Left x j (code v [q]) := by
  have e (i : Nat) : (Latched.pairs v q i).1=x (j-i) ∧
      ((Latched.pairs v q i).1 || (Latched.pairs v q i).2)=(x (j-i) || x (j-i+1)) := by
    induction i with
    | zero =>
      rw [Latched.pairs,Int.natCast_zero,Int.sub_zero,←a]
      by_cases z : x j=false
      · rw [b z];simp
      have k : x j=true := by cases u : x j <;> simp_all
      simp [k]
    | succ i ih =>
      have m : (Latched.pairs v q (i+1)).1=x (j-↑(i+1:Nat)) := by
        rw [Latched.pairs]
        change localRule (v i) _ _=_
        rw [←h,step,localRule,ih.2,localRule,
          show j-↑(i+1:Nat)=j-i-1 by omega]
        simp [Bool.xor_assoc]
      refine ⟨m,?_⟩
      rw [m,show j-↑(i+1:Nat)+1=j-i by omega]
      change (_ || (Latched.pairs v q i).1) = _
      rw [ih.1]
  intro i
  exact (e i).1.symm

private theorem play (d : Nat) (hd : d≤10) :
    Left (run plain d) 0 (code (skip base) (ReturnMemory.forward.drop d)) := by
  suffices ∀ t i : Nat, i+t=10 →
      Left (run plain i) 0 (code (skip base) (ReturnMemory.forward.drop i)) from
    this (10-d) d (by omega)
  intro t
  induction t with
  | zero =>
    intro i hi
    rw [show i=10 by omega,show ReturnMemory.forward.drop 10=[] by decide +kernel]
    intro n
    have e := plain_ready.next.1 (n+1)
    rw [show (0:Int)+1-↑(n+1:Nat)=0-↑n by omega] at e
    exact e
  | succ t ih =>
    intro i hi
    have h := ih (i+1) (by omega)
    have e : i<ReturnMemory.forward.length := by change i<10;omega
    rw [List.drop_eq_getElem_cons e]
    let q := ReturnMemory.forward[i]
    have u : q=(command.testBit i,false) := by
      simp only [q,ReturnMemory.forward,words,List.getElem_ofFn,Nat.zero_testBit]
      rfl
    have a : run plain i 0=q.1 := by
      rw [u]
      have k := columns plain_ready i (by omega) 0
      simpa [col,state] using k
    have b : run plain i 0=false → run plain i (0+1)=q.2 := by
      intro lo
      rw [u,plain_ready.read (by omega)]
      rw [a,u] at lo
      have cert : ∀ i : Fin 10, command.testBit i.val=false →
        (response false).testBit i.val=false := by decide +kernel
      exact cert ⟨i,by omega⟩ lo
    exact pull h a b

theorem source_eq : ReturnMemory.launch base=base := by
  funext n
  have p := play 0 (by decide) n
  exact p.symm.trans (plain_ready.1 n)

theorem straight (v : Tape) (k : Nat) :
    Agree (ReturnMemory.departing (ReturnMemory.reverseAt v) k) base (9*k+5) := by
  induction k with
  | zero => exact fun i hi => lead _ _ hi
  | succ k ih =>
    have p : Agree (skip (ReturnMemory.departing (ReturnMemory.reverseAt v) k))
        (skip base) (9*k+4) := by
      intro i hi
      exact ih (i+1) (by omega)
    rw [show 9*(k+1)+5=9*k+4+10 by omega]
    have u := p.code_of ReturnMemory.forward
    rw [show code (skip base) ReturnMemory.forward=base from source_eq] at u
    exact u

set_option maxRecDepth 15000 in
set_option maxHeartbeats 20000000 in
private theorem no_match : ∀ n : Fin 101, ∀ d : Fin 10, ¬∀ i : Fin 15,
    col (n.val+i.val) d.val=Latched.col i.val 0 := by decide +kernel

theorem plain_silent (t : Nat) : ¬FastReturn.alarm.fires (run plain t) := by
  intro h
  apply no_match ⟨t/10%101,by omega⟩ ⟨t%10,by omega⟩
  intro i
  have h := (FastReturn.alarm_iff.mp h).1 i
  rw [show -(i.val:Int)=↑(t/10:Nat)-↑(t/10+i.val:Nat) by omega,position plain_ready] at h
  change col (t/10%101+i.val) (t%10)=_
  rw [mod_col,show (t/10%101+i.val)%101=(t/10+i.val)%101 by omega,←mod_col,h]

end Rule30.Marker
