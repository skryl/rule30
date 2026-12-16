import Rule30.CopperAnthemAges

/-! The common odd geometric factor preserves the antiperiod. Reverse the two axes and complement the Quartet calibration to read NAND on the new tape family. -/
namespace Rule30.Copper.Anthem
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
open Quartet (Grid)
open Track.Latch.Silence (front_pick selected_at)
open Track (Triple High)
open Quartet (adapter mounted shift entry raw reader time moving atSite literal simulation actual strict)
set_option Elab.async false
set_option maxRecDepth 4096

variable {g : Grid} {f : Nat → Bool}
theorem stretch (h : g.Anti f) (b d : Nat) (o : d%2=1) :
    g.Anti (fun t => f (b+d*t)) := by
  intro t
  have e : d*g.D=g.D+2*g.D*(d/2) := by
    rw [Nat.mul_comm 2 g.D,Nat.mul_assoc,Nat.add_comm g.D,←Nat.mul_succ,
      show (2*(d/2)).succ=d by omega,Nat.mul_comm]
  dsimp only
  rw [Nat.mul_add,e,←Nat.add_assoc,←Nat.add_assoc,Grid.reset h,h]

theorem oddProduct {a b : Nat} (p : a%2=1) (q : b%2=1) : a*b%2=1 := by
  rw [Nat.mul_mod,p,q]

variable (g : Grid) (f : Nat → Bool)
def speed := g.rate f*g.turn true
def phase := g.start f+g.rate f*(g.u+g.v)

theorem three : 3≤speed g f := by
  have d : 2≤g.D := Nat.pow_le_pow_right (by decide : 0<2) (show 1≤g.k+1 by omega)
  have a : 0<g.rate f := by have := g.oddRate f;omega
  exact Nat.le_trans (show 3≤g.turn true by rw [Quartet.Grid.turn,if_pos rfl];omega)
    (Nat.le_mul_of_pos_left _ a)

theorem oddSpeed : speed g f%2=1 := by
  have d : 0<g.D := Nat.two_pow_pos _
  exact oddProduct (g.oddRate f) (by rw [Quartet.Grid.turn,if_pos rfl];omega)

variable {g f}
theorem reversed (h : g.Anti f) (x y : Bool) :
    f (phase g f+speed g f*g.diff x y)=(!nand x y) := by
  have a := Grid.reversed (stretch h (g.start f) (g.rate f) (g.oddRate f)) 0 x y true
  rw [if_pos rfl,Nat.zero_add,Nat.zero_add,Nat.mul_add,←Nat.add_assoc,←Nat.mul_assoc,
    Grid.calibrated h] at a
  exact a.trans (by cases x <;> cases y <;> rfl)

def sample (f : Nat → Bool) (d t : Nat) := !(f (d*t))
theorem sampling (h : g.Anti f) {w : Nat} (o : w%2=1) : g.Anti (sample f w) := by
  intro t
  have a := stretch h 0 w o t
  simp only [Nat.zero_add] at a
  rw [sample,sample,a]

theorem tuned (h : g.Anti f) {w : Nat} (o : w%2=1) (x y : Bool) :
    let f' := sample f w
    f (w*phase g f'+speed g f'*(w*g.diff x y))=nand x y := by
  have a := reversed (sampling h o) x y
  unfold sample at a
  rw [Nat.mul_add,Nat.mul_left_comm w (speed _ _)] at a
  exact Bool.not_inj a

end Rule30.Copper.Anthem
