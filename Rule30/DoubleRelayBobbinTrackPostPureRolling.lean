import Rule30.DoubleRelayBobbinTrackPostPurePenta
import Rule30.DoubleRelayBobbinTrackPostSeamBand
import Rule30.DoubleRelayBobbinTrackPostJudge

/-! The exact Resume appointment geometry is already deep enough.
On a halting case its rolling forty-class test requires both bits
arbitrarily late on a single row, regardless of the proposed sink. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Pure
open TrackChime.Courier
open HiddenTile.Ivy.Fifo (Word)
open Resume (log)
set_option Elab.async false

variable {P w : Word} {H : Prop} (h : Latch.Emitter P w H)

def required (i : Nat) := run (Resume.row h) (log h i).receipt 164

def Replay (x : Row) := ∀i,Band 0 x (log h i).date (log h i).hops (required h i)

theorem depth {M i : Nat} (l : M+1≤i) :
    M≤(log h i).date ∧ (log h i).date+M≤period 0*(log h i).hops := by
  have e := Seam.bounds h i
  have u := Resume.length h (i-1)
  have g := (Resume.later h (i-1)).2.1
  rw [Nat.sub_add_cancel (by omega)] at g
  rw [show period 0=64360 from rfl]
  omega

theorem every {x : Row} (e : Replay h x) {b : Bool}
    (g : ∀m,∃j≥m,required h j=b) : Deep 0 x b := by
  intro M
  obtain ⟨j,l,a⟩ := g (M+1)
  exact ⟨_,_,(depth h l).1,(depth h l).2,a ▸ e j⟩

theorem rotate (g : H) (b : Bool) : ∀m,∃j≥m,required h j=b := by
  obtain ⟨i,z⟩ := Resume.Wheel.rolling h g
  intro m
  let j := 40*m+i+20+(!b).toNat
  have u : i+20≤j := by unfold j;omega
  have f := z j u 0 (Nat.zero_le _)
  rw [Resume.Wheel.judge h j 0 (Nat.zero_le _)] at f
  have a : required h j=true ↔ j%40=(i+20)%40 :=
    (Resume.Wheel.receipt h j).trans f
  refine ⟨j,by unfold j;omega,?_⟩
  cases b
  · apply Bool.eq_false_iff.mpr
    intro e
    have v := a.mp e
    simp [j] at v
    omega
  apply a.mpr
  simp [j]
  omega

theorem no_replacement (g : H) {x : Row} (a : Tail x) : ¬ Replay h x := by
  intro e
  exact conflict a a (every h e (rotate h g false)) (every h e (rotate h g true))

end Rule30.DoubleRelay.Bobbin.Track.Post.Pure
