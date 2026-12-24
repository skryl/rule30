import Rule30.BobbinLogicTailPrimeEpochSwitchStripHeadRun

/-! A three-instruction pass. Its width first falls by four and then
rises twice by two. Cells behind the control boundary run an exact
eight-tick update. -/
namespace Rule30.WriteChain.Strip.Head.Train

def car : Word := [false,false,false,true]

def unit : Word := car++car++car

def line : Nat → Word → Word
  | 0,v => v
  | n+1,v => unit++line n v

def send (v : Word) := tape (unit++v) 3

theorem split (v : Word) (m n : Nat) : tape v (m+n)=tape (tape v m) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.add_succ,tape,ih,tape]

theorem splitTime (v : Word) (m n : Nat) :
    elapsed v (m+n)=elapsed v m+elapsed (tape v m) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.add_succ,elapsed,ih,split,elapsed,Nat.add_assoc]

theorem splitPlace (v : Word) (m n : Nat) :
    passed v (m+n)=passed v m+passed (tape v m) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.add_succ,passed,ih,split,passed,Nat.add_assoc]

theorem movie (v : Word) (n : Nat) :
    forward (pack v) (elapsed v n)=pad (passed v n) (pack (tape v n)) := by
  rw [extension,atSite,Head.run]

private theorem padDrop (w : Word) (p : Nat) :
    (pad p (pack w)).drop (2*p+2)=w := by
  induction p with
  | zero => rfl
  | succ p ih =>
    rw [show 2*(p+1)+2=2*p+2+1+1 by omega,pad,List.drop_succ_cons,List.drop_succ_cons,ih]

theorem front (v : Word) (n t p k : Nat)
    (c : elapsed v n=t) (s : passed v n=p) :
    (tape v n).take k=
      ((forward ((pack v).take (2*p+2+k+t)) t).take (2*p+2+k)).drop (2*p+2) := by
  rw [forward_take,←c,movie,s,←List.take_drop,padDrop]

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def allTails : Nat → (Word → Bool) → Bool
  | 0,q => q []
  | n+1,q => q [] && allTails n (fun w => q (false::w)) &&
    allTails n (fun w => q (true::w))

theorem checked {q : Word → Bool} {n : Nat} (h : allTails n q=true) (v : Word) :
    q (v.take n)=true := by
  induction n generalizing q v with
  | zero => exact h
  | succ n ih =>
    simp only [allTails,Bool.and_eq_true] at h
    cases v with
    | nil => exact h.1.1
    | cons x v =>
      cases x with
      | false => exact ih h.1.2 v
      | true => exact ih h.2 v

private theorem nextOne (v : Word) : (tape (unit++v) 1).take 2=[false,true] := by
  rw [front _ 1 4 4 2 rfl rfl]
  have h : (pack (unit++v)).take 16 =
      pack (unit++v.take 2) := by rfl
  rw [h]
  exact eq_of_beq (checked (q:=fun w =>
    ((forward (pack (unit++w)) 4).take 12).drop 10==[false,true])
    (n:=2) (by decide +kernel) v)

private theorem fromPair {v : Word} {a b : Bool} (h : v.take 2=[a,b]) (q : a || b) :
    instruction v=(2,0) := by
  cases v with
  | nil => contradiction
  | cons x v =>
    cases v with
    | nil => simp at h
    | cons y v =>
      change [x,y]=[a,b] at h
      cases h
      rw [instruction,code,Test]
      change (if a || b then _ else _) = _
      rw [q]
      rfl

private theorem third (v : Word) : (tape (unit++v) 2).take 2=[true,false] := by
  have s := fromPair (nextOne v) rfl
  have t : elapsed (unit++v) 2=6 := by rw [elapsed,s];rfl
  have p : passed (unit++v) 2=4 := by rw [passed,s];rfl
  rw [front _ 2 6 4 2 t p]
  have h : (pack (unit++v)).take 18=pack (unit++v.take 4) := by rfl
  rw [h]
  exact eq_of_beq (checked (q:=fun w =>
    ((forward (pack (unit++w)) 6).take 12).drop 10==[true,false])
    (n:=4) (by decide +kernel) v)

theorem actions (v : Word) :
    instruction (unit++v)=(4,4) ∧ instruction (tape (unit++v) 1)=(2,0) ∧
    instruction (tape (unit++v) 2)=(2,0) :=
  ⟨rfl,fromPair (nextOne v) rfl,fromPair (third v) rfl⟩

theorem clock (v : Word) : elapsed (unit++v) 3=8 ∧ passed (unit++v) 3=4 := by
  obtain ⟨_,a,b⟩ := actions v
  constructor
  · rw [elapsed,b,elapsed,a];rfl
  rw [passed,b,passed,a];rfl

theorem update (v : Word) :
    send v=(forward (pack (unit++v)) 8).drop 10 := by
  rw [←(clock v).1,movie,(clock v).2]
  exact (padDrop _ 4).symm

theorem length (v : Word) : (send v).length=v.length+12 := by
  have g := ledger (unit++v) 3
  rw [(clock v).1,(clock v).2,List.length_append,show unit.length=12 by rfl] at g
  unfold send
  omega

end Rule30.WriteChain.Strip.Head.Train
