import Rule30.ComplexityJoinBoard

/-! A uniform linear space and time bound for any sequence of selected maps. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan

namespace Field.Pair.Prime
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 18000
set_option exponentiation.threshold 2048
namespace SelectMap
open Rule30.Complexity.Positive (Pin)
open Five (Digit Map)
variable {α : Type}
open Switch (zero load_append load_early load_late)

theorem length_word : ∀ i j, (Five.word i j).length ≤ 11 := by decide +kernel

theorem length_redirect (i j : Digit) : (Five.redirect i j).length ≤ 57 := by
  rw [Five.redirect]
  split
  · decide
  simp only [List.length_append]
  have a := length_word i 4
  have b := length_word (Five.exchange i 4 j) 3
  have c : Five.erase43.length=13 := by rfl
  omega

theorem length_build (f : Map) (n : Nat) : (Five.build f n).length ≤ 57*n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    rw [Five.build,Five.extend,List.length_append,Nat.mul_succ]
    apply Nat.add_le_add ih
    split
    · exact length_redirect _ _
    exact Nat.le_trans (length_word _ _) (by decide)

theorem length_code (b : Bool) (w : List Five.Op) :
    (w.flatMap (code b)).length ≤ 12*w.length := by
  have a : ∀s q, (code s q).length ≤ 12 := by
    intro s q; cases s <;> cases q <;> decide
  induction w with
  | nil => exact Nat.le_refl 0
  | cons q w ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_succ,Nat.add_comm _ 12]
    exact Nat.add_le_add (a _ _) ih

theorem compile_size (p : Pin α) (f g : Map) : (compile p f g).length ≤ 6840 := by
  rw [compile,List.length_append,List.length_map,List.length_map,Five.complete,Five.complete]
  have a := length_code false (Five.build f 5)
  have b := length_code true (Five.build g 5)
  have c := length_build f 5
  have d := length_build g 5
  omega

theorem program_size (w : List (Branch α)) : (program w).length ≤ 6840*w.length := by
  induction w with
  | nil => exact Nat.le_refl 0
  | cons a w ih =>
    rw [program,List.flatMap_cons,←program,List.length_append,List.length_cons,
      Nat.mul_succ,Nat.add_comm _ 6840]
    exact Nat.add_le_add (compile_size _ _ _) ih

theorem cost (w : Script α) : width w ≤ 11914*w.length ∧ charge w ≤ 702*w.length := by
  induction w with
  | nil => exact ⟨Nat.le_refl 0,Nat.le_refl 0⟩
  | cons a w ih =>
    obtain ⟨c,p⟩ := a
    rw [width,charge,List.length_cons,Nat.mul_succ,Nat.mul_succ]
    have e : c.size≤11914 ∧ c.charge≤702 := by cases c <;> decide
    omega

theorem linear (w : List (Branch α)) :
    36+width (program w) ≤ 36+11914*6840*w.length ∧
    ticks (program w) ≤ 12+12*702*6840*w.length := by
  have e := cost (program w)
  have h := program_size w
  unfold ticks
  omega

end SelectMap
end Field.Pair.Prime
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
