import Rule30.TwoFeedbackRearInput
import Rule30.PulseCycle

/-!
The infinite command tape has a common ultimately periodic left
exterior for all four raw input pairs. The right exterior is blank.
-/
namespace Rule30.Two.Feedback.Control.Rear
open Recurrent
open Rotor.Front.Pulse (eventuallyRepeats half_period)

theorem periodic : ∃ a : Int, ∃ p : Nat, 0<p ∧ ∀ b c,
    (∀ j<a, board b c (j-p)=board b c j) ∧ ∀ j, 1000≤j → board b c j=false := by
  let x := board false false
  have h : eventuallyRepeats x := by
    apply half_period 7384 3354 5890 (-10792) (by decide)
    intro j lo
    have past : j+10792<0 := by omega
    have a : frame x 568 (j+10792)=tape (j+10792) :=
      (forever false false 1).base _ past
    have b : frame x 258 (j+10792)=tape (j+10792) :=
      (forever false false 0).base _ past
    change run x 7384 (j+7384)=run x 3354 (j+5890+3354)
    change run x 7384 (j+10792-6*568)=_ at a
    change run x 3354 (j+10792-6*258)=_ at b
    rw [show j+7384=j+10792-6*568 by omega,show j+5890+3354=j+10792-6*258 by omega,a,b]
  obtain ⟨a,p,hp,g⟩ := h
  refine ⟨min a 0,p,hp,fun b c => ⟨?_,blank b c⟩⟩
  intro j lo
  rw [same b c _ (by omega) (by omega),same b c _ (by omega) (by omega)]
  exact g _ (by omega)

end Rule30.Two.Feedback.Control.Rear
