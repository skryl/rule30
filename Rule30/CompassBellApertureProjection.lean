import Rule30.CompassBellApertureProjectionCore

/-!
A single diagnostic site can be fixed in advance, independently
of the operation, the data, and the answer. The phase of the edit
selects any unary function of x at the common deadline.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Aperture.Digits.Projection

open Watched (alarm flip)
open Watched.Control (Gap)
open Watched.Control.Twelve.Quarter (first second)
open Watched.Control.Twelve.Stagger.Return
open Ternary (Function3 row)
open Reuse (Decision)

def angle (g : Bool → Bool) : Fin 4 :=
  match g false,g true with
  | true,false => 0
  | false,false => 1
  | false,true => 2
  | true,true => 3

def atTick (j : Nat) (g : Bool → Bool) := 270+120*j+30*(angle g).val
def left (k : Nat) (g : Bool → Bool) := 4*k+4-(angle g).val
def atSite (k : Nat) (g : Bool → Bool) := site (left k g+4) 17
def delay (k : Nat) (g : Bool → Bool) := 30*(left k g+4)+88

theorem deadline (j k : Nat) (g : Bool → Bool) :
    atTick j g+delay k g=358+120*(j+(k+2)) := by
  unfold atTick delay left
  omega

theorem projection (k : Nat) (g : Bool → Bool) (x : Bool) :
    let u := first x (angle g).val
    second u (!u) (left k g)=g x := by
  cases a : g false <;> cases b : g true <;> cases x <;>
    simp [left,angle,a,b,first,second,show (3 : Fin 4).val=3 by rfl, show (2 : Fin 4).val=2 by rfl] <;> omega

theorem visit (j k : Nat) (g : Bool → Bool) (f : Function3) (x y z : Bool) :
    let s := row (j+(k+2)) f x y z
    let t := run s (atTick j g)
    Gap s (atTick j g) t ∧
    Position t (left k g+4) (first x (angle g).val) (second x (f x y z) (angle g).val) := by
  obtain ⟨a,b⟩ := (Ternary.loaded f x y z).visit j (k+2)
  rw [show 4*(k+2)=(left k g+4)+(angle g).val by unfold left;omega] at b
  obtain ⟨c,d⟩ := b.advance (angle g).val
  dsimp only [atTick]
  rw [Ternary.realizes,run_add]
  exact ⟨a.trans c,d⟩

/-- A raw Rule 30 segment before the switch and another afterwards.
The address depends only on the two distances and g. The two usual
digit sites retain their values at the intervention. -/
theorem fixed (j k : Nat) (g : Bool → Bool) (f : Function3) (x y z : Bool) :
    let s := row (j+(k+2)) f x y z
    let t := run s (atTick j g)
    let w := flip t (atSite k g)
    let u := first x (angle g).val
    let n := left k g
    Gap s (atTick j g) t ∧
    t (atSite k g)=(!u) ∧ w (atSite k g)=u ∧
    w (site (n+4) 22)=t (site (n+4) 22) ∧ w (site (n+4) 35)=t (site (n+4) 35) ∧
    Position (run w 120) n u (!u) ∧
    Decision w (delay k g) (g x) := by
  obtain ⟨a,b⟩ := visit j k g f x y z
  obtain ⟨p,q,r,t⟩ := b.find
  have c := b.written
  rw [projection k g x] at c
  exact ⟨a,p,q,r.trans b.bits.2.2.1.symm,t.trans b.bits.2.2.2.symm,b.write.2,c⟩

theorem outcome (j k : Nat) (g : Bool → Bool) (f : Function3) (x y z : Bool) :
    let s := row (j+(k+2)) f x y z
    let w := flip (run s (atTick j g)) (atSite k g)
    (alarm.eventually s ↔ f x y z=true) ∧ (alarm.eventually w ↔ g x=true) := by
  obtain ⟨_,_,_,_,_,_,_,a⟩ := fixed j k g f x y z
  refine ⟨Ternary.alarm_iff _ _ _ _ _,?_⟩
  cases e : g x <;> rw [e] at a
  · exact iff_of_false a (by decide)
  exact iff_of_true ⟨_,a.1⟩ rfl

end Rule30.Rotor.Front.Pair.Compass.Bell.Aperture.Digits.Projection
