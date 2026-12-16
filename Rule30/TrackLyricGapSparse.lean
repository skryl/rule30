import Rule30.TrackLyricGap
import Rule30.PentaTollEastStrikeGridSparseCycle

/-! Two isolated nine-bit comparisons detect the pulse. A listener can
therefore check the gap with 36 single-cell reads, all at site −881. -/
namespace Rule30.TrackLyric.Gap
open HiddenTile.Ivy.Fifo (Word)
open Penta.Toll.East.StrikeGrid
open Two.Feedback.Five (Held)
open Memory (stored)
open Burst (trip stopped listen)
set_option Elab.async false
set_option maxHeartbeats 800000
set_option maxRecDepth 750

theorem sparsePhase {x y : Row} {q : Bool} (k : Nat)
    (h : Held x (driver.load (stage k) y) (stored q)) :
    let v := Paired.update (listen k) q (run x 69108 168) (run x 69116 165)
    Sparse.Zone (run x 69537) (if k=0 then !v else v) := by
  rw [shape] at h
  dsimp only
  by_cases e : k=0
  · rw [if_pos e] at h ⊢
    subst k
    exact Sparse.heartbeatCycle (q:=q) (a:=false) (y:=y) h
  rw [if_neg e] at h ⊢
  exact Sparse.pairedCycle (a:=listen k) (q:=q) (y:=y) h

theorem probe (v : Word) (t : Nat) :
    Sparse.probe (install.row v) t ↔ beat (install.row v) t := by
  have h : Held (install.row v) (stock 0) (stored false) := by
    rw [built]
    exact driver.seed stage (stored false) v
  have w : Window.Tracks (install.row v) (event (install.row v)) :=
    fun k => (round k (runs h k)).1
  refine Sparse.equivalent ?_ w t
  intro k
  let x := install.row v
  have a := runs h k
  have b : Held (run x (524288*k)) (driver.load (stage k) (stock (k+1)))
      (stored (stopped x k)) := ⟨a.base.trans (driver.assembled stage k),a.data⟩
  rw [event,Burst.step,run_add,run_add,run_add]
  exact sparsePhase k b

def gap (x : Row) (t : Nat) := Sparse.probe x t ∧ Sparse.probe x (t+524288)

theorem positive (v : Word) (t : Nat) :
    gap (install.row v) t ↔ (∃k,t=524288*k+70515) ∧ trip (install.row v)=true := by
  rw [gap,probe,probe]
  exact timing _ _

theorem listener (v : Word) (cut : Nat) :
    (∃t,cut≤t ∧ t<cut+524288 ∧ gap (install.row v) t) ↔ trip (install.row v)=true := by
  simp only [gap,probe]
  exact late _ _

end Rule30.TrackLyric.Gap
