import Rule30.TwoFiveVelocityStrike

/-! The very same finite tape lets a live outcome choose the
duration of the next countdown. Its arithmetic pulse is measured
at an input-dependent time on one ray. All higher observations
are unaffected by truncation to blank tails. -/
namespace Rule30.Two.Feedback.Five.Arrival
open Rotor.Front (shift)
open Rotor.Front.Pair.Compass
open Rotor.Front.Pair.Compass.DoubleTape
open Direction (rawPair second)
open Guarded (Tile cells ticks)
open Velocity (out station time width)
open Ruler (frame)

/-- Bound n is the nonzero branch's number of full countdown passes. -/
def plan (n : Nat) (p u v : Bool) := Velocity.feed (size n) (control p u v)

def cap (ds : List Tile) (n : Nat) := width ds (size n)+7567

def patch (ds : List Tile) (n : Nat) (p u v q : Bool) : Row := fun i =>
  if i< -(cap ds n:Int) then false else Velocity.attach ds (plan n p u v) q i

def choose (q : Bool) (n : Nat) := if q then n else 0

variable {x : Row} {n i : Nat} {p u v : Bool} {ds : List Tile}

theorem exterior (ds : List Tile) (n : Nat) (p u v q : Bool)
    (j : Int) (hi : j< -(cap ds n:Int) ∨ 1<j) :
    patch ds n p u v q j=false := by
  rw [patch]
  split
  · rfl
  exact Velocity.blank _ _ _ _ (by omega)

theorem one (ds : List Tile) (n : Nat) (p u v : Bool) (j : Int) :
    patch ds n p u v false j≠patch ds n p u v true j ↔ j=0 := by
  rw [patch,patch]
  split
  · simp;omega
  exact Velocity.switch _ _ _

structure Meter (x : Row) (ds : List Tile) (n : Nat) (p u v q : Bool) : Prop where
  source : out x ds 0=Guarded.compute ds q
  guard : out x ds 1=true
  early : ∀ i, 0<i → i≤size n →
    Record (Velocity.magnitude (out x ds 0) i) (station x ds i)
  ready : Tap (station x ds (size n)) p u v

theorem metered (ds : List Tile) (pos : 0<n) (p u v q : Bool) :
    Meter (patch ds n p u v q) ds n p u v q := by
  let y := Velocity.attach ds (plan n p u v) q
  let x := patch ds n p u v q
  obtain ⟨_,a,b,g⟩ := Velocity.next ds (plan n p u v) q
  have same (j : Int) (lo : -(cap ds n:Int)≤j) : x j=y j := if_neg (by omega)
  have src (j : Int) (lo : 0≤j) : out x ds j=out y ds j :=
    Ruler.same same _ _ (by unfold cap width;omega)
  have eq (m : Nat) (le : m≤size n) (j : Int) (lo : -7567≤j) :
      station x ds m j=station y ds m j :=
    Ruler.same same _ _ (by unfold cap width;omega)
  have r : Routing.Op.LeftEq (out y ds) (Velocity.feed (size n) (control p u v)) := a
  have len : 0<size n := by cases n <;> simp [size] <;> omega
  refine ⟨(src 0 (by decide)).trans b,(src 1 (by decide)).trans g,?_,?_⟩
  · intro i hi le
    have h := Velocity.all r g i hi le
    rw [Velocity.align] at h
    change Record (Velocity.magnitude (out x ds 0) i) (station x ds i)
    rw [src 0 (by decide)]
    exact h.copy (fun _ hj => eq _ le _ (by omega))
  have s := (Velocity.route len r g).2
  rw [Velocity.align] at s
  exact fun j low hi => (eq _ (Nat.le_refl _) _ low).trans (s j hi)

theorem Meter.count {q : Bool} (a : Meter x ds n p u v q) (pos : 0<n) :
    Record (size (choose (out x ds 0) n)) (station x ds (size n)) := by
  have len : 0<size n := by cases n <;> simp [size] <;> omega
  have h := a.early _ len (Nat.le_refl _)
  rwa [show size (choose (out x ds 0) n)=Velocity.magnitude (out x ds 0) (size n) by
    cases out x ds 0 <;> rfl]

theorem Meter.elapsed {q : Bool} (a : Meter x ds n p u v q) (pos : 0<n)
    (hi : i≤choose (out x ds 0) n) :
    Trial (frame (inlet (station x ds (size n))) (129280*i))
      p u v (decide (i=choose (out x ds 0) n)) :=
  a.ready.command (a.count pos) hi

end Rule30.Two.Feedback.Five.Arrival
