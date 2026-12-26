import Rule30.SuccinctBalanceCheckTape
import Rule30.SuccinctBalanceCheckSubstitute

/-! Keep the phase fixed across every input literal by putting it at the beginning of a group of 29 slots. The zero decision is unchanged. -/
namespace Rule30.Succinct.Charge.Check.Compact
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 5300

open LampStop.Carrier29.Rim.Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner.Product.Checker
  (form)

def group (b : Bool) := b :: List.replicate 28 false
def spread (w : List Bool) := w.flatMap group
def patch (b : Bool) := tape (group b) 53
def reserve (n : Nat) := 7*(width (29*n)+6)-n-1

theorem length (w : List Bool) : (spread w).length=29*w.length :=
  flatSize group 29 (fun _ => rfl) w

theorem weight (w : List Bool) : (spread w).count true=w.count true := by
  induction w with
  | nil => rfl
  | cons b w h =>
    simp only [spread,List.flatMap_cons,List.count_append] at h ⊢
    rw [h]
    cases b <;> simp [group,List.count_replicate] <;> omega

theorem cost (b : Bool) : (patch b).length=20735 := by
  rw [patch,tapeSize]
  rfl

theorem stage (w : List Bool) : tape (spread w) 53=w.flatMap patch := by
  induction w with
  | nil => rfl
  | cons b w h =>
    change tape (group b ++ spread w) 53=_
    rw [tapeJoin,congruent (spread w) (q:=53) (by simp [group]),h,List.flatMap_cons]
    rfl

theorem allowance (n : Nat) :
    width (29*n)-29*n+202*(6+width (29*n))=29*reserve n+23 := by
  have g := (bounds (29*n)).1
  unfold reserve
  omega

theorem aligned (w : List Bool) :
    form (pad (spread w))=List.replicate 6 true ++ spread w ++
      List.replicate (29*reserve w.length+23) false := by
  have s := (bounds (29*w.length)).1
  have l : (pad (spread w)).length=6+width (29*w.length) := by
    simp only [pad,List.length_append,List.length_replicate,length]
    omega
  rw [form,l,pad,length,List.append_assoc (List.replicate 6 true ++ spread w),
    List.replicate_append_replicate,allowance]

end Rule30.Succinct.Charge.Check.Compact
