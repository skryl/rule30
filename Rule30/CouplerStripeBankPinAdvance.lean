import Rule30.CouplerStripeBankPinProgram

/-! At a turn, the live output and the untouched suffix are already in their literal layout. One more contact performs a conditional write and restores every remaining operand. -/
namespace Rule30.WriteChain.Bank
open Duplex (Bits Code First date)
open Rule30.Coupler
open Coupler.Stripe (ray Tail)
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

namespace Pin

variable {x : Row} {p q : Bits} {xs : List Bits}

theorem Loaded.digits (h : Loaded x p xs) : x 9=p.1 ∧ x 8=p.2 := by
  have a := enough xs
  rw [h 9 (by unfold range;omega),h 8 (by unfold range;omega)]
  exact cells p xs

theorem Loaded.space (h : Loaded x p (q::xs)) : gap x (start xs) := by
  have a := enough xs
  have b : 0<start xs := positivePhase _
  have z (i : Int) (l : 10+shift (start xs)≤i) (u : i<8) :
      x i=if 10+shift (start xs)<i then false else true := by
    rw [h i (by unfold range;rw [width];unfold shift at *;omega),tape,put,if_neg (by omega)]
    split
    · rfl
    rw [if_pos (by omega)]
  constructor
  · rw [z _ (by omega) (by unfold shift;omega),if_neg (by omega)]
  intro i l u
  rw [z _ (by omega) u,if_pos l]

theorem Loaded.inside (h : Loaded x p (q::xs)) :
    Loaded (across x (start xs)) q xs := by
  have a : 0<start xs := positivePhase _
  intro i g
  unfold range at g
  rw [across,Stripe.offset,h _ (by unfold range;rw [width];unfold shift;omega),tape,put,
    if_neg (by unfold shift;omega),if_neg (by omega),if_neg (by omega),Int.add_sub_cancel]

theorem Loaded.replace (h : Loaded x p xs) (c : Bool) :
    Loaded (replaceAt x c) (step p c) xs := by
  intro i g
  rw [replaceAt]
  by_cases e : i=8
  · rw [if_pos e,e,h.digits.1,h.digits.2,(cells ..).2]
    rfl
  rw [if_neg e,h i g]
  cases xs with
  | nil => simp [tape,base,e,step]
  | cons q xs => simp [tape,put,base,e,step]

theorem Loaded.advance (h : Loaded x p (q::xs)) :
    Loaded (after x (start xs)) (step q p.2) xs := by
  intro i l
  have v : 0<start xs := positivePhase _
  rw [contact h.space v (supported _ _) i l,h.digits.2]
  exact h.inside.replace p.2 i l

end Pin

end Rule30.WriteChain.Bank
