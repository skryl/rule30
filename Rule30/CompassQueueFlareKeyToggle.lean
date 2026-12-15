import Rule30.CompassQueueFlareKeyInstall

/-! The sampled bit alone decides the verdict once the opening word
is in place. Changing just this bit reverses the eventual alarm.
The change belongs only to a separate diagnostic orbit. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Key
open Center (word_bit)
open Center.Reverse (short)

variable {x : Row} {n t : Nat} {b : Bool}

theorem high (h : Open x n b) : begins x := by
  refine ⟨37+(2-address n),?_⟩
  intro i hi
  rw [base h _ (by unfold address gate;omega)]
  congr 1
  omega

theorem preserved (h : Open x n b) {y : Row} (e : ∀ i<tap n,y i=x i) :
    Open y n b := by
  constructor
  · intro i hi
    rw [e _ (by unfold tap;omega)]
    exact h.1 i hi
  rw [←h.2]
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases g : i<17
  · rw [word_bit _ _ g,word_bit _ _ g,e _ (by unfold tap;omega)]
  have f := Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_of_not_gt g)
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short ..) f),
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short ..) f)]

theorem atRest (h : Open x n b) : rings x ↔ x (tap n)=b :=
  exact (t:=0) (high h) h

theorem toggle (h : Open x n b) :
    rings (Copy.flip x (tap n)) ↔ ¬rings x := by
  have g : Open (Copy.flip x (tap n)) n b :=
    preserved h (fun i hi => by rw [Copy.flip,if_neg (by omega)])
  rw [atRest g,atRest h,Copy.flip,if_pos rfl]
  cases x (tap n) <;> cases b <;> decide

theorem diagnostic (z : begins x) (h : Open (run x t) n b) :
    rings (Copy.flip (run x t) (tap n)) ↔ ¬rings x := by
  rw [toggle h,atRest h,exact z h]

theorem posted (h : Open x n b) (f : x (tap n)=b) :
    first x (3+26*(n+2)) := sent (t:=0) (high h) h f

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Key
