import Rule30.TrackFrontWakeLimit

namespace Rule30.TrackFront.Wake
open Rotor.Front.Pair.Compass.Queue.Flare
open QueueVeto.FuseTrack.History (Edge)
set_option maxRecDepth 4096
set_option Elab.async false
set_option maxHeartbeats 480000

variable {x : Row} {a d e i j p q m : Int} {t : Nat}

open Tower (Quiet)
open Coupler.Wicket (Ready Low)

theorem keeps (h : Ready x a) (u : Nat)
    (w : ∀ j,11*j≤u → ¬Low x a j) : ∃v,Base (run x u) a v := by
  have g := Coupler.Wicket.before h (k:=u/11) (fun j l => w j (by omega))
  have b := Coupler.Wicket.hold g.1 (fun y => w _ (by omega) (g.2.1.mp y))
    (t:=u%11) (by omega)
  rw [←run_add,show 11*(u/11)+u%11=u by omega] at b
  exact ⟨_,b.1⟩

theorem grows (l : 0<m) {i j : Nat} (b : i≤j) : margin m i≤margin m j := by
  induction j with
  | zero => rw [show i=0 by omega];exact Int.le_refl _
  | succ j ih =>
    by_cases g : i=j+1
    · rw [g];exact Int.le_refl _
    have z := ih (by omega)
    rw [margin]
    omega

theorem positive (s : 0<p) (k : Nat) : 0<mass p k := by
  induction k generalizing p with
  | zero => exact s
  | succ k ih => rw [mass];exact ih (by omega)

def horizon (a d p : Int) := wait a d p + span a d
def endAt (a d p : Int) := width a d p (wait a d p+10)

theorem safe (s : 0<p) (h : Ready x a) (l : horizon a d p≤t)
    (w : ∀j,11*j+span a d≤t → ¬Low x a j) :
    ¬Tile (run x t) d (endAt a d p) p := by
  let b := t-horizon a d p
  let y := run x (11*(b/11))
  have e : t=11*(b/11)+(wait a d p+b%11+span a d) := by
    unfold b horizon at *
    omega
  have r : Ready y a := Coupler.Wicket.before h (fun j k => w j (by omega))
  have z : ∀u≤wait a d p + b%11,∃v,Base (run y u) a v := by
    intro u g
    apply keeps r
    intro j k v
    apply w (b/11+j) (by omega)
    rw [Low,Nat.mul_add,run_add]
    exact v
  have g : 0<ceiling a d p := positive s _
  have u := grows g (show wait a d p + b%11≤wait a d p+10 by omega)
  have f := vanish s (show wait a d p ≤ wait a d p + b%11 by omega)
    (Coupler.Wicket.spot r.1) z
  intro c
  rw [e,run_add] at c
  apply f
  intro i j k
  apply c i j
  unfold endAt width
  unfold width at k
  omega

theorem missing (s : 0<p) (h : Quiet x a) (l : horizon a d p≤t) :
    ¬Tile (run x t) d (endAt a d p) p :=
  safe s h.1 l (fun j _ => h.2 j)

end Rule30.TrackFront.Wake
