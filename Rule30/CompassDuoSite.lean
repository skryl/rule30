import Rule30.CompassAxleMotion
import Rule30.ForwardWitnessWord

/-!
A continuous test for the one-pair Axle reader. Use the three
physical origin flags and the front pair at the same tick.
All three walkers round upward, including on the one negative leg.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Duo

open Axle (denominator)
open Queue (budget)
open ForwardBeat (clear)

structure Bank where
  x : Int
  y : Int
  z : Int

def site (d : Nat) (x : Int) := -((-x)/denominator d)

def twice (d : Nat) (a : Bank) :=
  (site d a.x=0 ∧ site d a.y=0) ∨ (site d a.x=0 ∧ site d a.z=0) ∨
    (site d a.y=0 ∧ site d a.z=0)

def flash (d : Nat) (a : Bank) (pair : Bool × Bool) := twice d a ∧ pair≠clear

def shift (a v : Bank) (k : Nat) : Bank :=
  ⟨a.x+v.x*k,a.y+v.y*k,a.z+v.z*k⟩

def speed (d : Nat) (v : Bank) :=
  let C := denominator d;
  -C≤v.x ∧ v.x≤C ∧ -C≤v.y ∧ v.y≤C ∧ -C≤v.z ∧ v.z≤C

def away (d : Nat) (x : Int) := x≤ -denominator d ∨ 0<x

def safe (d : Nat) (a : Bank) :=
  (away d a.x ∧ away d a.y) ∨ (away d a.x ∧ away d a.z) ∨ (away d a.y ∧ away d a.z)

variable {d : Nat} {x v : Int} {a : Bank}

theorem range (d : Nat) : 12544≤denominator d := by
  have h := Axle.room d
  have := Nat.two_pow_pos d
  unfold denominator
  omega

theorem move (a : -denominator d≤v) (b : v≤denominator d) (x : Int) :
    -1≤site d (x+v)-site d x ∧ site d (x+v)-site d x≤1 ∧
    0≤(-x-v)%denominator d ∧ (-x-v)%denominator d<denominator d := by
  have k := range d
  have h := Winch.speed (C:=denominator d) (-x) (-v) (by omega) (by omega) (by omega)
  rw [show -x+ -v= -(x+v) by omega] at h
  unfold site
  rw [show -x-v= -(x+v) by omega]
  omega

theorem update (d : Nat) (x v : Int) :
    let C := denominator d
    site d (x+v)=site d x-((-x)%C-v)/C ∧
      (-(x+v))%C=((-x)%C-v)%C := by
  have h := Axle.update d (-x) (-v)
  simp only [site,show -(x+v)= -x+ -v by omega,Int.sub_eq_add_neg,h.1,h.2,Int.neg_add,and_self]

theorem origin (d : Nat) (x : Int) :
    x=0 ↔ site d x=0 ∧ (-x)%denominator d=0 := by
  unfold site
  have := Axle.origin d (-x)
  omega

theorem off (a : away d x) : site d x≠0 := by
  have k := range d
  rw [site]
  rcases a with h|h
  · have l := (Int.le_ediv_iff_mul_le (show 0<denominator d by omega)).mpr
      (show 1*denominator d≤ -x by omega)
    omega
  have l := (Int.ediv_lt_iff_lt_mul (show 0<denominator d by omega)).mpr
    (show -x<0*denominator d by omega)
  omega

theorem on (d : Nat) : site d 0=0 := by simp [site]

theorem quiet (h : safe d a) : ¬twice d a := by
  rcases h with ⟨u,v⟩|⟨u,v⟩|⟨u,v⟩ <;>
    simp [twice,off u,off v]

theorem dark (h : safe d a) (pair : Bool × Bool) : ¬flash d a pair :=
  fun e => quiet h e.1

end Rule30.Rotor.Front.Pair.Compass.Duo
