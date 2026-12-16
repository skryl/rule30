import Rule30.CopperQuartetGrid

/-! Odd dilation and one origin shift choose the orientation of the square. A second increment reverses precisely the two entries with the first input high. -/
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
variable (g : Grid)
def diff (x y : Bool) := (if x then g.u else 0)+(if y then g.v else 0)
def turn (rev : Bool) := if rev then 2*g.D-1 else 1
def step := 2^(g.k+1-g.r)
def speed (rev flip : Bool) := g.turn rev+(if flip then g.step else 0)
def origin (i : Nat) (rev phase : Bool) :=
  i+(if rev then g.u+g.v else 0)+(if phase then g.D else 0)

theorem odd (rev flip : Bool) : g.speed rev flip%2=1 := by
  have p : g.step%4=0 := by
    have d := g.lt
    have l := g.room
    rw [step,show g.k+1-g.r=g.k-1-g.r+2 by omega,Nat.pow_add,show 2^2=4 from rfl]
    omega
  have b : 0<g.D := Nat.two_pow_pos _
  cases rev <;> cases flip <;> simp only [speed,turn,if_true,if_false,Bool.false_eq_true] <;> omega

theorem cancel (x y : Bool) : g.diff x y+g.diff (!x) (!y)=g.u+g.v := by
  cases x <;> cases y <;> simp [diff,Nat.add_comm]

theorem stretched (x y : Bool) :
    ∃n,g.step*g.diff x y=(if x then g.D else 0)+2*g.D*n := by
  have b : g.step*g.u=g.D := by
    have := g.lt
    have := g.room
    rw [step,u,←Nat.pow_add,Nat.sub_add_cancel (by omega)]
    rfl
  let m := 2^(g.s-(g.r+1))
  have v : g.step*g.v=2*g.D*m := by
    rw [←b,show g.v=g.u*2*m by
      unfold u v m
      rw [←Nat.pow_succ,←Nat.pow_add,Nat.add_sub_of_le g.lt],
      ←Nat.mul_assoc,←Nat.mul_assoc,Nat.mul_comm 2]
  refine ⟨if y then m else 0,?_⟩
  cases x <;> cases y <;> simp [diff,Nat.mul_add,b,v]

variable {g} {f : Nat → Bool}

theorem reset (h : g.Anti f) (t n : Nat) : f (t+2*g.D*n)=f t := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,show t+(2*g.D*n+2*g.D)=t+2*g.D*n+g.D+g.D by omega,h,h,ih]
    simp

theorem reversed (h : g.Anti f) (t : Nat) (x y rev : Bool) :
    f (t+(if rev then g.u+g.v else 0)+g.turn rev*g.diff x y)=
    f (t+g.diff (x ^^ rev) (y ^^ rev)) := by
  cases rev
  · simp [turn]
  have b : 0<g.D := Nat.two_pow_pos _
  have p : g.turn true*g.diff x y+g.diff x y=2*g.D*g.diff x y := by
    rw [←Nat.succ_mul,Nat.succ_eq_add_one,show g.turn true+1=2*g.D by
      simp only [turn,if_true];omega]
  have a := g.cancel x y
  simp only [if_true,Bool.xor_true]
  rw [show t+(g.u+g.v)+g.turn true*g.diff x y=
    t+g.diff (!x) (!y)+2*g.D*g.diff x y by omega,reset h]

theorem evaluate (h : g.Anti f) (i : Nat) (rev flip phase x y : Bool) :
    f (g.origin i rev phase+g.speed rev flip*g.diff x y)=
    (f (i+g.diff (x ^^ rev) (y ^^ rev)) ^^ (x && flip) ^^ phase) := by
  obtain ⟨n,w⟩ := g.stretched x y
  have a : f (i+(if rev then g.u+g.v else 0)+g.speed rev flip*g.diff x y)=
      (f (i+g.diff (x ^^ rev) (y ^^ rev)) ^^ (x && flip)) := by
    rw [speed,Nat.add_mul,←Nat.add_assoc]
    cases flip
    · simp [reversed h]
    simp only [if_true,Bool.and_true,w,←Nat.add_assoc]
    rw [reset h]
    cases x
    · simp [reversed h]
    rw [if_pos rfl,h,reversed h]
    simp
  rw [origin,Nat.add_right_comm _ (if phase then g.D else 0)]
  cases phase
  · simp [a]
  rw [if_pos rfl,h,a]
  simp
end Grid

end Rule30.Copper.Quartet
