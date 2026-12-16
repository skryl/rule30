import Rule30.CouplerFlareTable

/-! Every replacement of the generated word. All sixteen masks
have a first catch. Only the unedited row has the original date. -/
namespace Rule30.Coupler.FlareMark
open Rotor.Front.Pair.Compass
open Queue
open Queue.Fast (Clock Top)
open Queue.Tower.Sentry.Canal.Refrain (program current marked mark agrees active)
open Queue.Flare
open Center.Reverse (word short)
open Center (word_bit)
open Pulse (Word)
open Ruler (frame)
open Watched.Control.Motion.Vault (Ray.walk)
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option Elab.async false

open Resend (scan sample arrival)

variable (n : Nat) (f : Fault)

theorem read (j : Nat) (h : j≤slot f) :
    sample (restart n f) (site n) j false (decide (j≠slot f)) := by
  have u := verified f
  unfold test at u
  have v := Resend.checked (back n f) (progress n f 6 (by decide)) u j (by omega)
  rwa [Nat.zero_add] at v

private theorem baseOf {x : Row} {a : Int} {k : Nat}
    (p : ∀ j≤k,sample x a j false (decide (j≠k))) : Port.Rest x a :=
  (p 0 (Nat.zero_le _)).1

theorem restored : Port.Rest (restart n f) (site n) := baseOf (read n f)

private theorem firstOf {x : Row} {a : Int} {k : Nat}
    (p : ∀ j≤k,sample x a j false (decide (j≠k))) :
    Port.firstDouble x a k := by
  refine ⟨?_,?_⟩
  · have g := (p k (Nat.le_refl _)).2
    rw [show decide (k≠k)=false by simp] at g
    exact g
  intro j l h
  have v := (p j (Nat.le_of_lt l)).2.2.symm.trans h.2
  rw [decide_eq_false_iff_not] at v
  omega

theorem cut : Port.firstDouble (restart n f) (site n) (slot f) :=
  firstOf (read n f)

theorem after (t : Nat) (l : t≤11*slot f+9) :
    (arrival (run (restart n f) t) (site n) ↔ t=11*slot f+9) ∧
    (Port.pulse (run (restart n f) t) (site n) ↔ t=11*slot f+9) := by
  refine ⟨?_,Resend.pulse (restored n f) (cut n f) l⟩
  rw [Resend.arrived (restored n f) (cut n f) l,(read n f (t/11) (by omega)).2.2,
    decide_eq_false_iff_not]
  omega

theorem found :
    first (restart n f) (11*slot f+9+31+26*n) :=
  ((restored n f).delay _).mpr ⟨_,(restored n f).start (cut n f),rfl⟩

theorem exclusive : date f=1230 ↔ f=0 := by revert f;decide +kernel

end Rule30.Coupler.FlareMark
