import Rule30.ForwardPulseRead
import Rule30.ForwardDelayClock

/-!
Two lengths suffice at a command. At fixed program and chosen
head the next wait is a linear combination of these lengths,
and each length changes only by a constant factor.
-/
namespace Rule30.ForwardPulse
open Rotor.Front.Pair.Compass
open Queue (panel phase limit skip production)
open Pulse (Word)
open CTS (Program)
open ForwardSlice (Device device)
open ForwardDelay (beat entries twiceBeat nextBeat)

structure Clock where
  index : Nat
  front : Nat
  rear : Nat
  deriving DecidableEq, Repr

def Clock.wait (c : Clock) (d : Device) (a : Nat) (b : Bool) :=
  ((if b then 94 else 96)+112*a)*c.front + d.amount (3*c.index) b*c.rear

def Clock.next (c : Clock) (d : Device) (b : Bool) : Clock :=
  ⟨(c.index+1)%d.size,8*c.front,2^(d.room (3*c.index) b)*c.rear⟩

def shape (p : Program) (j : Nat) (w : Word) : Clock :=
  ⟨(phase p j).val,beat p j,beat p (limit j w)⟩

theorem grow (p : Program) (j : Nat) (b : Bool) (w : Word) :
    (shape p j (b::w)).next (device p) b=shape p (j+3) (w++production p j b) :=
  congrArg (fun c : ForwardDelay.Clock => Clock.mk c.index c.front c.rear)
    (ForwardDelay.grow p j b w)

theorem charge (p : Program) (j : Nat) (b : Bool) (w : Word) :
    (panel p).P*Queue.cost p j b w =
      (if b then 1 else 3)*beat p j+
      (device p).amount (3*(phase p j).val) b*beat p (limit j (b::w)) := by
  have pop : (panel p).P*skip j b=(if b then 1 else 3)*beat p j := by
    cases b
    · rw [skip,if_neg (by decide),Nat.mul_add,←beat,←beat,twiceBeat]
      simp
      omega
    simp [skip,beat]
  rw [Queue.cost,Nat.mul_add,pop,(entries p j b).1,Queue.consLimit,beat,beat,
    ←Nat.mul_assoc (panel p).P (2^(limit _ _)),Nat.mul_comm _ (Queue.body _)]

theorem delay (p : Program) (j a : Nat) (b : Bool) (w : Word) :
    closing a (beat p j)+(shape p j (b::w)).wait (device p) a b=
      (panel p).P*Queue.cost p j b w+opening a (beat p (j+3)) := by
  rw [charge,nextBeat,opening,closing,Clock.wait,shape,
    Nat.mul_left_comm (17+16*a) 8]
  cases b <;> simp only [Bool.false_eq_true,if_true,if_false,Nat.add_mul,Nat.mul_assoc] <;>
    omega

theorem duration (a U : Nat) : opening a U+26*U=closing a U := by
  rw [opening,closing,←Nat.add_mul,show 17+16*a+26=43+16*a by omega]

end Rule30.ForwardPulse
