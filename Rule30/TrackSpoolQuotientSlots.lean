import Rule30.TrackSpoolQuotient
import Rule30.LampStopOctaveOps

/-!
Direct eight-state operation sequences for a single quotient order.
Each output position uses eighteen operations, independent of the data,
divisor, multiplier and branch. Only the two bracketed operations and
the exit depend on the local marker. A charged exit advances the
residue after the final group probe in an input slot.
-/
namespace Rule30.TrackSpool.Quotient
open LampStop.Octave (Op execute execute_append)

def idle : List Op := List.replicate 8 .idle

/-- Rotate 0,…,k by one, fixing every larger value. -/
def forward : S → List Op
  | 0 => idle
  | 1 => [.s01] ++ List.replicate 7 .idle
  | 2 => [.s12,.s01] ++ List.replicate 6 .idle
  | 3 => [.s23,.s12,.s01] ++ List.replicate 5 .idle
  | 4 => [.s34,.s23,.s12,.s01] ++ List.replicate 4 .idle
  | 5 => [.s34,.r345,.s34,.s23,.s12,.s01] ++ List.replicate 2 .idle
  | 6 => [.s56,.s34,.r345,.s34,.s23,.s12,.s01,.idle]
  | 7 => [.s67,.s56,.s34,.r345,.s34,.s23,.s12,.s01]

def backward : S → List Op
  | 0 => idle
  | 1 => [.s01] ++ List.replicate 7 .idle
  | 2 => [.s01,.s12] ++ List.replicate 6 .idle
  | 3 => [.s01,.s12,.s23] ++ List.replicate 5 .idle
  | 4 => [.s01,.s12,.s23,.s34] ++ List.replicate 4 .idle
  | 5 => [.s01,.s12,.s23,.s34,.s34,.r345] ++ List.replicate 2 .idle
  | 6 => [.s01,.s12,.s23,.s34,.s34,.r345,.s56,.idle]
  | 7 => [.s01,.s12,.s23,.s34,.s34,.r345,.s56,.s67]

def test (b : Bool) : Op := if b then .s34 else .s56

def advance (k : S) (b : Bool) : List Op := if b then forward k else idle

def exit (k : S) (b last : Bool) : List Op :=
  if last && b then idle else backward k

def slot (k : S) (b last : Bool) : List Op :=
  forward k ++ [test b,test b] ++ exit k b last

def dispatch : List Op :=
  [.merge,.s34,.s23,.s12,.merge,.s34,.s23,.merge,.s34,.r345,.s56,.s67,
    .merge,.s34,.r345,.s56,.merge,.s34,.r345,.merge,.r345,.s56,.s67]

theorem size_dispatch : dispatch.length=23 := rfl

set_option maxRecDepth 5000
set_option maxHeartbeats 4000000

theorem dispatch_ok : ∀q, execute dispatch q=collapse q := by decide +kernel

theorem rotations : ∀k, (forward k).length=8 ∧ (backward k).length=8 ∧
    ∀q, execute (forward k) q=count k.val true q ∧
      (execute (forward k) q=0 ↔ q=k) ∧
      execute (backward k) (execute (forward k) q)=q := by decide +kernel

theorem idle_ok : ∀q, execute idle q=q := by decide +kernel

theorem twice : ∀b q, execute [test b,test b] q=q := by decide +kernel

theorem size_advance (k : S) (b : Bool) : (advance k b).length=8 := by
  cases b
  · rfl
  exact (rotations k).1

theorem advance_ok (k q : S) (b : Bool) : execute (advance k b) q=count k.val b q := by
  cases b
  · exact idle_ok q
  exact ((rotations k).2.2 q).1

theorem size_slot (k : S) (b last : Bool) : (slot k b last).length=18 := by
  have h : idle.length=8 := rfl
  rw [slot,List.length_append,List.length_append,(rotations k).1,exit]
  split <;> simp [h,(rotations k).2.1]

theorem slot_ok (k q : S) (b last : Bool) :
    execute (slot k b last) q=if last then count k.val b q else q := by
  rw [slot,execute_append,execute_append,twice,exit]
  obtain ⟨a,_,c⟩ := (rotations k).2.2 q
  cases last <;> cases b <;> simp only [Bool.false_and,Bool.true_and,
    Bool.false_eq_true,if_false,if_true,idle_ok,c]
  · rfl
  exact a

end Rule30.TrackSpool.Quotient
