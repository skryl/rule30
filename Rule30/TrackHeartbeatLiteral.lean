import Rule30.TrackHeartbeatExternal
import Rule30.TrackOriginClock

namespace Rule30.TrackHeartbeat
open Ruler (frame)
set_option maxRecDepth 8192
set_option Elab.async false

/-! The distinct-orbit Script encoding does not rely on a
common master. Its genuine times are an affine expansion of
the original strobes, so the same rate constraints apply. -/

open DoubleRelay.Bobbin
open TrackOrigin (loaded literalClock)
open Track.Latch

variable {n : Nat} (p : Program n) (s : Config n)

theorem leftmost : Center.Edge (loaded p s) 0 := by
  rw [loaded,TrackOrigin.literalRow]
  exact (TrackOrigin.ready _ _).1

theorem scriptOrder : Ordered (literalClock p s) := by
  intro j k e
  induction k with
  | zero => rw [show j=0 by omega];exact Nat.le_refl _
  | succ k ih =>
    by_cases l : j=k+1
    · rw [l];exact Nat.le_refl _
    exact Nat.le_trans (ih (by omega)) (Nat.le_of_lt (TrackOrigin.rises (TrackOrigin.live p s) k))

theorem scriptSparse : Sparse (literalClock p s) := by
  obtain ⟨D,h⟩ := rare (Track.Latch.Script.correct p s) false
  refine ⟨D,fun j => Nat.le_trans (h j) (Nat.mul_le_mul_right _ ?_)⟩
  rw [literalClock,TrackOrigin.date (TrackOrigin.live p s (j+1))]
  apply Nat.le_trans _ (Nat.le_add_left _ _)
  exact Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)

theorem literalStray (i : Int) (b : Bool) (W T : Nat) :
    ∃t,T≤t ∧ run (loaded p s) t i=b ∧ ∀j,t+W<literalClock p s j ∨
      literalClock p s j+W<t :=
  stray (leftmost p s) (scriptOrder p s) (scriptSparse p s) i b W T

theorem literalPair {a b : Int} (l : a<b) {u v : Nat} (h : 0<u) (k : 0<v) (W T : Nat) :
    ∃t,T≤t ∧ (run (loaded p s) (t+u) a≠run (loaded p s) t a ∨
      run (loaded p s) (t+v) b≠run (loaded p s) t b) ∧ ¬Near (literalClock p s) t W :=
  outside (leftmost p s) l (scriptOrder p s) (scriptSparse p s) h k W T

end Rule30.TrackHeartbeat
