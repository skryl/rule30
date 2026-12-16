import Rule30.CopperLoopPlate

/-! The available launch dates are one modulo 2^(k+301) at command k.
The placement depends on k alone. -/
namespace Rule30.Copper.Loop
open Rotor.Front.Pair.Compass
open Queue.Tower.Sentry.Canal
open Queue.Fast (Clock Top)
open Ruler (frame)
open DoubleTape (Returns)
open QueueVeto.Generated (rank ref anchor delay distance offset empty nonzero calm)

structure Setup where
  k : Nat
  w : Nat
  positive : 0<w

def translated (x : Row) (d : Nat) : Row := fun i => x (i+↑d)
theorem evolve (x : Row) (d t : Nat) (j : Int) :
    run (translated x d) t j=run x t (j+↑d) := by
  induction t generalizing j with
  | zero => rfl
  | succ t ih =>
    rw [run,step,ih,ih,ih,run,step,show j-1+↑d=j+↑d-1 by omega,
      show j+1+↑d=j+↑d+1 by omega]

theorem move (x : Row) (d t : Nat) (j : Int) :
    frame (translated x d) t j=frame x t (j+↑d) := by
  rw [frame,evolve,frame,show j+↑t+↑d=j+↑d+↑t by omega]

variable (q : Setup)

def span := QueueVeto.Generated.span q.k*q.w
def date := span q+1
def ray : Int := 31-↑(date q)
def lag := delay q.k+shift q.k
def entry := date q-lag q
def roof : Int := ↑(delay q.k)-↑(date q)
def medium := translated anchor (shift q.k)
def pos := ref.tap (rank q.k)-↑(shift q.k)

theorem budget : lag q+1≤date q := by
  have l : distance q.k≤Copper.locate anchor 0 0 (2^rank q.k) := (Odometer.first_spec ..).1
  have u : Copper.locate anchor 0 0 (2^rank q.k)≤
      ((0:Int)-Copper.bottom 0 (2^rank q.k)).toNat := (Odometer.first_spec ..).1
  have h : 0<2^rank q.k := Nat.two_pow_pos _
  have m : QueueVeto.Generated.span q.k≤span q := Nat.le_mul_of_pos_right _ q.positive
  have s := limit q.k
  unfold lag delay date
  unfold QueueVeto.Generated.span at m
  unfold Copper.bottom at u
  omega

theorem sum : entry q+lag q=date q := Nat.sub_add_cancel (by have := budget q;omega)

theorem enough : 31≤lag q := by unfold lag delay;omega

theorem position : pos q=ray q+↑(entry q) := by
  have := sum q
  unfold lag delay at this
  rw [pos,offset,ray]
  omega

theorem summit : roof q+↑(entry q)= -↑(shift q.k) := by
  have := sum q
  unfold roof lag at *
  omega

theorem strict : ray q<roof q := by
  have l : ref.tap (rank q.k)<ref.tap 0 := ref.decreasing (by unfold rank;omega)
  have a := offset q.k
  have m : ref.tap 0=0-↑(ref.distance 0) := rfl
  unfold roof ray delay
  omega

end Rule30.Copper.Loop
