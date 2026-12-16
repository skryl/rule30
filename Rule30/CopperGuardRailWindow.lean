import Rule30.CopperGuardRail

/-!
The entire local history eventually agrees with a suffix of a
single master history. The master age determines the aperture.
It extends one current lag west and half a lag east, and so
eventually contains any prescribed finite window.
-/
namespace Rule30.Copper.GuardRail
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Ruler (frame)
open CTS (Program)
open DoubleRelay.Bobbin.Track.Retry
open Rail (lag block site record)
open GuardSuffix (Sensor Filter Entry Solves path Hit Meets)
set_option maxRecDepth 8192
set_option Elab.async false

variable (p : Program) (w : Word)
def view (x : Row) (t : Nat) : Row := fun i => run x t (site p t+i)
def Window (a : Nat) (i : Int) := -↑(lag p a)≤i ∧ 2*i≤↑(lag p a)
def cutoff (r : Nat) := block p (4*shift p w+2*r+6)

theorem atSite (x : Row) (t : Nat) (i : Int) :
    view p x t i=frame x t (i-↑(lag p t)) := by
  rw [view,site,frame]
  congr 1
  omega

theorem aperture {t r : Nat} (h : cutoff p w r≤t) :
    4*shift p w+2*r+6≤lag p t ∧
      ∀i : Int,-↑r≤i → i≤↑r → Window p (shift p w+t) i := by
  have g := covered p _ _ h
  have a : 4*shift p w+2*r+6≤lag p (shift p w+t) :=
    covered _ _ _ (Nat.le_trans h (Nat.le_add_left _ _))
  exact ⟨g,by intro i l u;unfold Window;omega⟩

theorem same {t r : Nat} (h : cutoff p w r≤t) (i : Int)
    (a : Window p (shift p w+t) i) :
    view p ((Queue.code p).row w) t i=view p (base p) (shift p w+t) i := by
  have u := (aperture p w h).1
  rw [atSite,atSite,installed,←Ruler.add]
  rcases step p t (shift p w) (by omega) with e|⟨e,s,l,z⟩
  · rw [e]
  unfold Window at a
  rw [e,z,silent p _ _ _ (by omega) (by omega),silent p _ _ _ (by omega) (by omega)]

theorem fixed {t r : Nat} (h : cutoff p w r≤t) (i : Int)
    (a : -↑r≤i) (b : i≤↑r) :
    view p ((Queue.code p).row w) t i=view p (base p) (shift p w+t) i :=
  same p w h i ((aperture p w h).2 i a b)

theorem record_suffix {t : Nat} (h : cutoff p w 0≤t) :
    record p ((Queue.code p).row w) t=record p (base p) (shift p w+t) := by
  simpa only [view,Int.add_zero] using fixed p w h 0 (by decide) (by decide)

theorem common (v : Word) (r : Nat) :
    ∃a b : Nat,∀t i,-↑r≤i → i≤↑r →
      view p ((Queue.code p).row w) (a+t) i=view p ((Queue.code p).row v) (b+t) i := by
  let c := cutoff p w r+cutoff p v r
  refine ⟨shift p v+c,shift p w+c,?_⟩
  intro t i l m
  rw [fixed p w (r:=r) (by unfold c;omega) _ l m,
    fixed p v (r:=r) (by unfold c;omega) _ l m]
  rw [show shift p w+(shift p v+c+t)=shift p v+(shift p w+c+t) by omega]

end Rule30.Copper.GuardRail
