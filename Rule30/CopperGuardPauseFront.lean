import Rule30.CopperGuardPauseSensor

/-!
On the master Rail the first A+1+n samples of every sufficiently
late block are all blank across the receiver's entire aperture.
The true pulse and the canonical pulse induce the very same
transformation, including the running success bit.
-/
namespace Rule30.Copper.GuardPause
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Ruler (frame)
open CTS (Program)
open DoubleRelay.Bobbin.Track.Retry
open Rail (lag block site record)
open GuardSuffix (Sensor Filter Entry Solves path Hit Meets)
set_option maxRecDepth 8192
set_option Elab.async false
open GuardRail (view shift base Next Often Run states promote)

variable {m : Nat} (p : Program) (d : SensorBox m)
def signal (k a : Nat) : Drive (PairState m) :=
  fun u => update d (decide (u=a)) (view p (base p) (block p k+u))
def blank (b : Bool) := update d b (fun _ => false)
def effect (a k : Nat) (s : Fin m) :=
  walk (signal p d k a) (s,false) (width p k)

variable {p d} {r k n u : Nat} {w : Word}

theorem dark (h : begin p w r n≤k) (l : u<shift p w+1+n) (i : Int)
    (a : -↑r≤i) (b : i≤↑r) :
    view p (base p) (block p k+u) i=false := by
  have s := (lower h).2.2
  have t := length p k
  have g := Rail.at_block p (k:=k) (t:=block p k+u) (by omega) (by omega)
  rw [GuardRail.atSite,g]
  unfold begin at h
  exact GuardRail.silent _ _ _ _ (by omega) (by omega)

theorem head (q : Radius d r) (h : begin p w r n≤k) (l : u<shift p w+1+n)
    (a : Nat) :
    signal p d k a u=if u=a then blank d true else blank d false := by
  have t := q (decide (u=a)) _ (fun _ => false) (dark h l)
  funext x
  rw [signal,update,t]
  by_cases y : u=a <;> simp only [blank,update,y,↓reduceIte] <;> rfl

theorem same (q : Radius d r) (h : begin p w r (2*m)≤k) (s : Fin m) :
    effect p d (shift p w) k s=effect p d (index (2*m) (shift p w)) k s := by
  apply move (capacity m) (blank d false) (blank d true) _ (signal p d k)
    (lower h).2.2 (fun i t l => head q h l i)
  intro t g _
  have x := small (2*m) (shift p w)
  rw [signal,signal,decide_eq_false (by omega : t≠shift p w),
      decide_eq_false (by omega : t≠index (2*m) (shift p w))]

theorem physical (q : Radius d r) (h : begin p w r (2*m)≤k) :
    segment p d w (atBlock p w k) (width p k)=
      effect p d (index (2*m) (shift p w)) k (runBox p d w (atBlock p w k)) := by
  rw [←same q h,segment,effect]
  apply agree
  intro t l
  rw [drive,unique h l,signal]
  obtain ⟨u,z,_⟩ := lower h
  have m := q (decide (t=shift p w)) _ _ (GuardRail.fixed p w
    (r:=r) (t:=atBlock p w k+t) (by omega))
  rw [←Nat.add_assoc,z] at m
  funext y
  rw [update,update,m]

end Rule30.Copper.GuardPause
