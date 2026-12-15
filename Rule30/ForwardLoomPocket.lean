import Rule30.ForwardLoomSparkShortCycle

/-! A complete small example. The source program consumes two
input bits, then either empties or enters an endless writing cycle.
The detector sees only absolute site two at each ordinary tick. -/
namespace Rule30.ForwardLoom.Spark.Pocket
open Rotor.Front.Pair.Compass.Queue
open Rotor.Front.Pair.Compass.Queue.Flare
open Fast (Clock Top)
open Rotor.Front.Pair.Compass.Pulse (Word)
open Watched.Control.Motion.Vault.Ray (walk)
open Two.Feedback.Five.Watch
open SparseTag.Tide
open Column.Heartbeat (pulse lost breaks)
set_option maxRecDepth 4000
open Focus.Path (live state)

def program : CTS.Program where
  size := 3
  positive := by decide
  rules j := if j.val=0 then [true] else if j.val=1 then [false,true] else []

def stop (a : Bool) := if a then 3 else 2
def amount (a : Bool) := if a then 473 else 27
def duration (a : Bool) := 8*amount a
def toLoop (a : Bool) := if a then 4 else 1
def machine (a b : Bool) (k : Nat) := state program [a,b] k
def waiting : CTS.Config program := ⟨⟨1,by decide⟩,[true]⟩

theorem emptyAt (a : Bool) : CTS.halted (machine a false (stop a)) := by
  cases a <;> rfl

theorem cycle (a : Bool) (k : Nat) : machine a true (toLoop a+3*k)=waiting := by
  induction k with
  | zero => cases a <;> rfl
  | succ k ih =>
    rw [Nat.mul_succ,←Nat.add_assoc]
    rw [machine,state,Focus.Path.plus]
    change iterateSource CTS.next (machine a true (toLoop a+3*k)) 3=_
    rw [ih];rfl

theorem active (a : Bool) (i : Nat) : ¬CTS.halted (machine a true i) := by
  intro e
  have h (j : Nat) : CTS.halted (machine a true (i+j)) := by
    induction j with
    | zero => exact e
    | succ j ih =>
      change CTS.halted (state program [a,true] (i+j+1))
      rw [Focus.Path.successor]
      change CTS.halted (CTS.next (machine a true (i+j)))
      rw [CTS.next,show (machine a true (i+j)).tape=[] from ih]
      exact ih
  have q := h (toLoop a+2*i)
  rw [show i+(toLoop a+2*i)=toLoop a+3*i by omega,cycle] at q
  cases q

theorem result (a b : Bool) :
    Halts CTS.next CTS.halted (CTS.initial program [a,b]) ↔ b=false := by
  cases b
  · exact iff_of_true ⟨_,emptyAt a⟩ rfl
  exact iff_of_false (by rintro ⟨i,e⟩;exact active a i e) (by decide)

theorem before (a b : Bool) : live program [a,b] (stop a) := by
  intro i l
  have c : i=0 ∨ i=1 ∨ i=2 := by unfold stop at l;split at l <;> omega
  rcases c with rfl|rfl|rfl <;> cases a <;> cases b <;> unfold CTS.halted <;> first | decide | contradiction

end Rule30.ForwardLoom.Spark.Pocket
