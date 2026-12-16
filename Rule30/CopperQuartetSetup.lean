import Rule30.CopperQuartetRail

/-! One odd rate and one date, chosen from a reference clock and the dimensions alone. The optional reserve z permits early and late installations. -/
namespace Rule30.Copper.Quartet
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass
open Queue.Binary (age body parse elapsed Move)
open Queue.Fast (Clock shape)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Tower.Sentry.Canal hiding extra
open Pulse (Word)
open Ruler (frame)
open Track.Latch.Pair (payload)
open GuardFork (Socket)
open Chant (program)
open Track.Latch.Silence (front_pick selected_at)
open Track (Triple High)
open Track.Latch (Emitter)
set_option Elab.async false
set_option maxRecDepth 4096

namespace Grid
variable (g : Grid) (f : Nat → Bool)

/-- The first congruent date no earlier than the width-only reserve. -/
def delta (b : Nat) := (g.start f+2*g.D*b-b)%(2*g.D)
theorem width (b : Nat) : g.delta f b<2*g.D := by
  have : 0<g.D := Nat.two_pow_pos _
  exact Nat.mod_lt _ (by omega)

variable {g f}
theorem align (h : g.Anti f) (b a : Nat) :
    f (b+g.delta f b+a)=f (g.start f+a) := by
  let n := g.start f+2*g.D*b-b
  have e : b≤2*g.D*b :=
    Nat.le_mul_of_pos_left _ (by have : 0<g.D := Nat.two_pow_pos _;omega)
  have d : g.delta f b+2*g.D*(n/(2*g.D))=n := Nat.mod_add_div _ _
  have l : b+n=g.start f+2*g.D*b := by unfold n;omega
  rw [←reset h _ (n/(2*g.D)),
    show b+g.delta f b+a+2*g.D*(n/(2*g.D))=g.start f+a+2*g.D*b by omega,reset h]
end Grid

def host (h n t : Nat) : Socket := ⟨p,K h n,t,0⟩

variable (h n : Nat)
def ref (t : Nat) :=
  let q := host h n 0
  q.clock.row (q.bias+t) q.ray

theorem anti : (grid h n).Anti (ref h n) := by
  let q := host h n 0
  intro t
  change q.clock.row (q.bias+(t+2^(q.command+1))) (q.clock.tap (q.command+1))=_
  rw [←Nat.add_assoc,Bool.eq_not_of_ne (q.clock.front _ _).1]
  rfl

def rate := (grid h n).rate (ref h n)
theorem odd : rate h n%2=1 := Grid.oddRate _ _
theorem positive : 0<rate h n := by have := odd h n;omega

variable (z : Nat)

def baseline := shift (host h n 0) (rate h n)+rate h n*age 0 (tape h false false)+z
def delay := z+(grid h n).delta (ref h n) (baseline h n z)
def rig := host h n (delay h n z)
def row (x y : Bool) := mounted (rig h n z) (rate h n) (tape h x y)

theorem duration : (rig h n z).elapsed=delay h n z :=
  Unison.resetTime (host h n 0) (delay h n z)

theorem limits : z≤delay h n z ∧ delay h n z<z+4*2^K h n := by
  have v := (grid h n).width (ref h n) (baseline h n z)
  rw [Grid.twice,show (grid h n).k=K h n from rfl] at v
  unfold delay
  omega

theorem measure (t : Nat) (u : Word) (k : Nat) :
    Unison.measure (host h n t) (adapter (host h n t) (rate h n) u) k=
      ref h n (shift (host h n 0) (rate h n)+rate h n*age 0 u+k) := by
  rw [Unison.measure,entry _ _ (odd h n)]
  unfold ref Socket.ray shift Socket.bias
  dsimp only
  rw [show (host h n t).clock=(host h n 0).clock from rfl,
    show (host h n t).command=(host h n 0).command from rfl,
    Nat.add_assoc,Nat.add_assoc,Nat.add_assoc]

theorem contact (x y : Bool) :
    let q := rig h n z
    run (row h n z x y) q.tick (Chant.port q)=nor x y := by
  dsimp only
  rw [row,mounted,Unison.readPort,duration,rig,measure,affine h n,Nat.mul_add]
  have w : shift (host h n 0) (rate h n)+
      (rate h n*age 0 (tape h false false)+rate h n*(grid h n).diff x y)+delay h n z=
      baseline h n z+(grid h n).delta (ref h n) (baseline h n z)+rate h n*(grid h n).diff x y := by
    unfold baseline delay
    unfold baseline
    omega
  rw [w,Grid.align (anti h n)]
  exact Grid.calibrated (anti h n) x y

end Rule30.Copper.Quartet
