import Rule30.DoubleRelayBobbinTrackQuietAnchorAxisSource

/-! Calibrate on an entirely neutral family. Marking the chosen
axis adds a constant to the age for every word on every edge.
A single adjustment to the appointment removes that constant. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Quiet.Anchor.Axis
open HiddenTile.Ivy.Fifo (Word line)
open TrackBeacon (clock)
open Four (relay source table)
set_option Elab.async false


def stride := 2^9*65535
def surcharge : Nat → Nat
  | 0 => 2*(256^2+256^5)
  | j+1 => 2^56*surcharge j

def initial (w : Word) := age 0 (Weave.input w)

theorem transfer (w : Word) :
    initial (cold (true::w))=initial (cold (false::w))+stride := by
  simp [initial,age,cold,block,head_byte,stride]
  omega

private theorem change (b : Bool) (w : Word) :
    initial (block true b ++ w)=initial (block false b ++ w)+surcharge 0 := by
  cases b <;> simp [initial,age,block,head_byte,surcharge] <;> omega

private theorem scale (x : Bool) {u v : Word} {r : Nat} (g : initial u=initial v+r) :
    initial (block false x ++ u)=initial (block false x ++ v)+2^56*r := by
  cases x <;> simp [initial,age,block,head_byte] at * <;> omega

theorem displaced (b : Bool) {j : Nat} {w : Word} (l : j≤w.length) :
    age 0 (packet b j w)=initial (cold (put b j w))+surcharge j := by
  change initial (data b j w)=_
  induction j generalizing w with
  | zero =>
    rw [data,put]
    exact change b (cold w)
  | succ j ih =>
    cases w with
    | nil => contradiction
    | cons x w =>
      rw [List.length_cons] at l
      rw [data,put,cold,List.flatMap_cons,←cold,surcharge]
      exact scale x (ih (by omega))

def power (n : Nat) := 2^(161+112*n)
def base (n : Nat) := 2^(span n+50)
def curve (n i : Nat) : Paint := fun w =>
  clock.row (initial (cold w)+base n+1+stride*i) (clock.tap (span n+2))

theorem sweep (n : Nat) : Sweep (curve n) := by
  intro i
  funext w
  rw [side,side,curve,curve,transfer,Nat.mul_succ]
  apply congrArg (fun u => clock.row u (clock.tap (span n+2)))
  omega

theorem relation (n : Nat) : stride*power n=2^(span n+2)*65535 := by
  rw [stride,power,Nat.mul_right_comm,←Nat.pow_add,span]
  congr 2 <;> omega

theorem anti (n : Nat) : Anti (curve n) (power n) := by
  intro i w
  simp only [curve,Nat.mul_add stride i,←Nat.add_assoc,relation,clock.stride]
  simp

def shift (n : Nat) := phase n (power n) (curve n)
def which (n : Nat) := field n (curve n (shift n))
def family (n : Nat) := labels n (curve n (shift n)) (which n)
def contact (n : Nat) := base n+1+stride*shift n-surcharge (which n)
def input (n : Nat) (w : Word) (b : Bool) := packet b (which n) w

theorem capacity (n : Nat) :
    shift n≤2*power n ∧ which n≤n ∧ 2^(n+1)≤8*((n+1)*(family n).length) :=
  choose n (sweep n) (anti n)

theorem nodup (n : Nat) : (family n).Nodup := unique _ _ _

variable {n : Nat} {w : Word} (l : w∈family n)
include l

theorem label : w.length=n := (pair l).1

theorem fitting (b : Bool) : age 0 (input n w b)≤base n := by
  have e : (input n w b).length+2≤span n+50 := by
    rw [input,packet,Weave.length,size,label l,span]
    omega
  have t := Nat.pow_le_pow_right (by decide : 0<2) e
  have h := Station.bound (input n w b)
  rw [Nat.pow_add] at t
  rw [age,Nat.pow_zero,Nat.one_mul,base]
  omega

theorem common (b : Bool) :
    age 0 (input n w b)+contact n=
      initial (cold (put b (which n) w))+base n+1+stride*shift n := by
  have e := fitting l b
  have h : which n≤w.length := by rw [label l];exact (capacity n).2.1
  rw [input,displaced b h] at e
  rw [input,displaced b h,contact]
  omega

theorem odd : contact n%2=1 := by
  have e := common l true
  rw [initial,age,age,Nat.pow_zero,Nat.one_mul,Nat.one_mul,base,Nat.pow_succ',
    stride,Nat.mul_assoc] at e
  omega

theorem capture (b : Bool) :
    ray (board (input n w b)) (span n+1) (contact n)=b := by
  have e : ray (board (input n w b)) (span n+1) (contact n)=
      clock.row (age 0 (input n w b)+contact n) (clock.tap (span n+2)) := by
    rw [clock.add,show clock.P=1 by rfl,Nat.one_mul]
    rfl
  rw [e,common l]
  exact (pair l).2 b

end Rule30.DoubleRelay.Bobbin.Track.Quiet.Anchor.Axis
