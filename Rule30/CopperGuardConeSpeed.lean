import Rule30.CopperGuardCone

/-!
A tap at rank r cannot be farther west than the original boundary
minus one period and two dyadic frame lengths. Once the launch age
is at least five halves of the frame length, the ordinary laboratory
coordinate must therefore move east at least linearly with age.
-/
namespace Rule30.Copper.GuardCone
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Queue.Fast (Clock raw)
open Queue.Binary (age elapsed)
open Queue.Flare.Focus.Path (state live)
open CTS (Program)
open Ruler (frame)
set_option maxRecDepth 8192
set_option Elab.async false

def spot (c : Clock) (r n : Nat) := c.tap r+↑(c.P*n)
def room (c : Clock) (a : Int) (d : Nat) (i : Int) :=
  i-a+↑d+↑(c.P*c.E)
def budget (c : Clock) (a : Int) (d : Nat) (i : Int) := (room c a d i).toNat
def Ready (c : Clock) (r n : Nat) := 5*2^r≤2*(c.E+n)

variable {c : Clock} {r n d : Nat} {a i : Int}

theorem scaled {k : Nat} (h : k*2^r≤2*(c.E+n)) :
    k*(c.P*2^r)≤2*(c.P*c.E+c.P*n) := by
  rw [←Nat.mul_add,Nat.mul_left_comm k,Nat.mul_left_comm 2]
  exact Nat.mul_le_mul_left _ h

theorem West.departure (h : West c.x a d) (r n : Nat) :
    ↑(c.P*c.E+c.P*n)-2*↑(c.P*2^r)≤room c a d (spot c r n) := by
  have z := h.tap (c:=c) r
  unfold room spot
  omega

theorem West.speed (h : West c.x a d) (g : Ready c r n) :
    ↑(c.P*c.E+c.P*n)≤5*room c a d (spot c r n) := by
  have z := h.departure (c:=c) r n
  have v := scaled g
  omega

theorem West.range (h : West c.x a d) (g : Ready c r n)
    (q : spot c r n≤i) :
    c.P*2^r≤2*budget c a d i ∧ c.P*c.E+c.P*n≤5*budget c a d i := by
  have z := h.departure (c:=c) r n
  have v := scaled g
  unfold budget room at *
  omega

theorem West.rank (h : West c.x a d) (g : Ready c r n)
    (q : spot c r n≤i) : r≤(2*budget c a d i).log2 := by
  have e := Nat.le_trans (Nat.le_mul_of_pos_left _ c.positive) (h.range g q).1
  exact (Nat.le_log2 (by have := Nat.two_pow_pos r;omega)).mpr e

theorem West.arrival (h : West c.x a d) (g : Ready c r n)
    {t : Nat} (q : spot c r n+↑t≤i) :
    c.P*c.E+c.P*n+t≤5*budget c a d i := by
  have u := h.speed g
  unfold budget room at *
  omega

theorem West.high (h : West c.x a d) (g : 9*2^r≤2*(c.E+n)) :
    5*↑(c.P*c.E+c.P*n)≤9*room c a d (spot c r n) := by
  have z := h.departure (c:=c) r n
  have v := scaled g
  omega

theorem West.carry (h : West c.x a d) (g : 9*2^r≤2*(c.E+n)) (i : Int) :
    5*↑(c.P*c.E+c.P*n)-9*room c a d i≤9*(spot c r n-i) := by
  have u := h.high g
  unfold room at *
  omega

end Rule30.Copper.GuardCone
