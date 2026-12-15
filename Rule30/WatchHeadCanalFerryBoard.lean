import Rule30.WatchHeadCanalFerryPad

/-! A single moving ray and a single stationary readout date can
serve any one of the contacts at 0,4,...,4K. The installation
parameter u selects which contact. It does not specify its bit. -/
namespace Rule30.Cable.Ferry

open Quick.Seven.Library.Steer.Back (repair restore)
open Rotor.Front.Pair.Compass.Queue
set_option maxRecDepth 4500
open Ruler (frame)
open Dual.Guard (Pass)

def T (K : Nat) := duration K
def home (K : Nat) := Oscillator.pin (T K)+3*↑K+4
def place (K u : Nat) := home K+↑(4*u:Nat)
def strip (K u : Nat) := pad (T K) (K-u) (7*u)
def join (K u : Nat) (x : Row) : Row := fun i =>
  if i<place K u then strip K u i else run x (4*u) i
def install (K u : Nat) (x : Row) :=
  repair x (4*u) (place K u-1) (join K u x)

variable {K u : Nat} {x z : Row}

theorem room (K : Nat) : Flare.site 0≤home K := by
  rw [home,Oscillator.coordinate];unfold Flare.site;omega

theorem portEq (l : u≤K) : port (T K) (K-u) (7*u)=place K u := by
  unfold port target place home;omega

theorem fits (l : u≤K) : 4*u+(duration (K-u)+7*u)=T K := by
  unfold T duration;omega

theorem installed (K u : Nat) (x : Row) :
    run (install K u x) (4*u)=join K u x ∧
    ∀t≤4*u,∀i>place K u-1-↑(4*u:Nat)+↑t,run (install K u x) t i=run x t i := by
  apply restore
  intro i l
  exact if_neg (by omega)

theorem trace (K u : Nat) (x : Row) (t : Nat) (i : Int) (l : home K≤i) :
    frame (install K u x) t i=frame x t i := by
  have a : ∀j≥home K,install K u x j=x j :=
    fun j v => (installed K u x).2 0 (Nat.zero_le _) j (by unfold place;omega)
  exact Ruler.same a _ _ l

theorem lowerRow (K u : Nat) (x : Row) :
    Below (run (install K u x) (4*u)) (strip K u) (place K u) := by
  rw [(installed K u x).1]
  exact fun i l => if_pos l

theorem transfer (h : Below z (strip K u) (place K u)) (l : u≤K) :
    Pass (T K) z (duration (K-u)+7*u) (z (place K u)) := by
  rw [←portEq l] at h ⊢
  exact pass h

theorem free (h : Below x (strip K u) (place K u)) (l : u≤K)
    (q : Transit x (place K u) (K-u) z) :
    Pass (T K) z (4+7*u) (x (place K u)) := by
  rw [←portEq l] at h q ⊢
  exact q.pass h

theorem installedPass (x : Row) (l : u≤K) :
    Pass (T K) (install K u x) (T K) (frame x (4*u) (home K)) := by
  have g := transfer (lowerRow K u x) l
  have b : run (install K u x) (4*u) (place K u)=frame x (4*u) (home K) :=
    trace K u x _ _ (Int.le_refl _)
  unfold Pass at *
  rwa [←run_add,fits l,b] at g

theorem calibrated (x : Row) (l : u≤K) :
    Oscillator.calibrated (install K u x) (T K) :=
  (installedPass x l).1

end Rule30.Cable.Ferry
