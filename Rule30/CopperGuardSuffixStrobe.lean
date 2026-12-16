import Rule30.CopperGuardSuffixTrack
import Rule30.CopperGuardSuffixGate
/-!
Use Span's one-tap test at stroboscopic master times. The computation
gets the current master age but never gets the input's origin date.
-/
namespace Rule30.Copper.GuardSuffix
variable {m : Nat}
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass hiding after bit
open Ruler (frame)
set_option maxRecDepth 8192
set_option Elab.async false
open TrackSignal.Span (stride clock Walk Report Action)
open Queue.Binary (age)
open DoubleRelay.Bobbin

variable (P w : Word)

def probe : Probe := fun t x =>
  let a := t/stride P
  decide (stride P ∣ t) && TrackSignal.Span.done P (TrackSignal.Span.rank a) a.log2 x

theorem launch (k : Nat) :
    frame ((span P).code.row w) (stride P*k)=(clock P).row (age 0 w+k) := by
  rw [(span P).prepared,←Ruler.add]
  change frame _ (stride P*age 0 w+stride P*k)=frame _ (stride P*(age 0 w+k))
  rw [Nat.mul_add]
  rfl

theorem fired (t : Nat) :
    probe P ((span P).clock w+t) (frame ((span P).code.row w) t)=true ↔
      stride P ∣ t ∧ Action P (frame ((span P).code.row w) t) none := by
  have h : stride P ∣ (span P).clock w := Nat.dvd_mul_right _ _
  by_cases e : stride P ∣ t
  · obtain ⟨k,rfl⟩ := e
    rw [launch,TrackSignal.Span.action]
    change probe P (stride P*age 0 w+stride P*k) _=true ↔ _
    rw [←Nat.mul_add]
    simp only [probe,Nat.mul_div_cancel_left _ (TrackSignal.Span.period P),
      decide_eq_true_eq,Bool.and_eq_true,Nat.dvd_mul_right,true_and,TrackSignal.Span.answer]
    split <;> simp_all
  have u : ¬stride P ∣ (span P).clock w+t := mt (Nat.dvd_add_iff_right h).mpr e
  simp [probe,u,e]

theorem scheduled {x y : Row} {j : Nat} (h : Walk P x j y) :
    ∃ k, y=frame x (stride P*k) := by
  induction j generalizing y with
  | zero => rw [TrackSignal.Span.Walk] at h; exact ⟨0,by rw [Nat.mul_zero,Ruler.origin,h]⟩
  | succ j ih =>
    rw [TrackSignal.Span.Walk] at h
    obtain ⟨z,d,h,_,rfl⟩ := h
    obtain ⟨k,rfl⟩ := ih h
    exact ⟨k+d,by rw [←Ruler.add,Nat.mul_add]⟩

end Rule30.Copper.GuardSuffix
