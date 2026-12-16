import Rule30.TrackFrontWakeLift

namespace Rule30.TrackFront.Wake
open Rotor.Front.Pair.Compass.Queue.Flare
open QueueVeto.FuseTrack.History (Edge)
set_option maxRecDepth 4096
set_option Elab.async false
set_option maxHeartbeats 480000

variable {x : Row} {a d e i j p q m : Int} {t : Nat}

theorem cap (h : Tile x d a p) (s : 0<p) (g : Edge x a q) :
    a≤d+p+142 := by
  apply Int.le_of_not_gt
  intro l
  let i := d+(a-p-d)%143
  have z : d≤i := by unfold i;omega
  have u : i+p<a := by unfold i;omega
  have w := h i z (by omega)
  rw [g.1 _ u,g.1 _ (by omega)] at w
  apply g.2
  have f := h (a-p) (by omega) (by omega)
  rw [Int.sub_add_cancel,g.1 (a-p) (by omega)] at f
  rw [f]
  exact (same (by unfold i;omega)).trans (w.symm.trans (same (by unfold i;omega)))

def span (a d : Int) := (d-a+32).toNat
def ceiling (a d p : Int) := mass p (span a d)
def width (a d p : Int) (t : Nat) :=
  a + margin (ceiling a d p) t + trim p (span a d)
def wait (a d p : Int) := (ceiling a d p+143).toNat

theorem vanish (s : 0<p) (l : wait a d p≤t)
    (g : Edge x a q) (w : ∀u≤t,∃v,Base (run x u) a v) :
    ¬Tile (run x (t+span a d)) d (width a d p t) p := by
  intro h
  rw [run_add,width] at h
  obtain ⟨b,c,f,z⟩ := lift s (Int.le_refl _) h
  change b≤ceiling a d p at f
  have y : d-↑(span a d)≤a-32 := by unfold span;omega
  have r := pull c f y w z
  have k := cap r c g
  unfold wait at l
  omega

end Rule30.TrackFront.Wake
