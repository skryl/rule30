import Rule30.BobbinLogicReturnCyclerRelayDrop

/-! A common readout distinguishes all ten (instruction, residue)
pairs. The high digits of the count do not affect this measurement. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Relay
open Action (act)
open Calls.Cut.Sensor (fast fast_eq)
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 7000000

theorem five (l : Tape) : act (Reel.ticks 3 5) l=l := by
  cases l with
  | nil => rfl
  | cons x xs =>
    have h : send x (Reel.ticks 3 5)=⟨x,[]⟩ := by decide +revert +kernel
    rw [act,h]
    exact congrArg (List.cons x) (Action.none xs)

theorem reduced (b : Bool) (n : Nat) (l : Tape) :
    act (fields b n) l=act (fields b (n%5)) l := by
  have k (j : Nat) :
      act (fields b (n%5+5*j)) l=act (fields b (n%5)) l := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.mul_succ,←Nat.add_assoc]
      simp only [fields,Reel.ticks_add,Action.append,five] at ih ⊢
      exact ih
  simpa only [Nat.mod_add_div] using k (n/5)

def first (n : Digit) := 4+n
def second (b : Bool) (n : Digit) : Digit :=
  (if b then [3,0,4,4,1] else [4,2,2,1,4])[n.val]!
def final (b : Bool) (n : Digit) : Digit :=
  (if b then [0,0,3,4,1] else [4,4,0,3,0])[n.val]!

def trace (a q : Digit) : Tape := [4,a,q]
def which (a q : Digit) : Bool := q==second true (a-4)
def tailPhase (a q : Digit) := final (which a q) (a-4)

theorem labels (b : Bool) (n : Digit) :
    which (first n) (second b n)=b ∧ first n-4=n := by
  decide +revert +kernel

theorem finite (b : Bool) (n : Digit) :
    act (fields b n.val) (trace (first n) (second b n)) =
      [first n,second b n,final b n] := by
  rw [←fast_eq]
  decide +revert +kernel

theorem decode (b : Bool) (n : Nat) :
    ∃a q, which a q=b ∧ a-4=phase n ∧
      act (fields b n) (trace a q)=[a,q,tailPhase a q] := by
  obtain ⟨e,g⟩ := labels b (phase n)
  refine ⟨_,_,e,g,?_⟩
  rw [reduced,tailPhase,e,g]
  exact finite b (phase n)

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Relay
