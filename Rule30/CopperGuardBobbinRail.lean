import Rule30.CopperGuardBobbinSearch

/-!
One program and one contact per width. The presentation time
of the all-X zero is the baseline. Its strobe phase makes this
one low pass, while every nonzero increment gives a high veto.
-/
namespace Rule30.Copper.GuardBobbin
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word line tick takeOne)
open ForwardLoom.Bobbin (source X Y Logic.bit)
open ForwardLoom.Bobbin.Fifo
open Queue.Flare.Focus.Path (state live)
open Queue.Binary (age body)

open GuardThread (Rail)
open GuardBatch (bias)

def target (n : Nat) := age (K n) (zeros n)
def wait (m : Nat) := target (N m)-origin (N m)
def D (m : Nat) := wait m+(plan m).t
def rig (m : Nat) : Rail :=
  ⟨source,S m,(plan m).p,D m,(accepted m).2.1⟩

def board (w : Word) := (rig w.length).sender (code w)
def row (w : Word) := (rig w.length).row (code w)
def stamp (w : Word) := (rig w.length).stamp (code w)
def tickAt (w : Word) := (rig w.length).tick (code w)
def T (m : Nat) := (rig m).socket.tick
def lag (m : Nat) := (rig m).stride*(plan m).t

theorem idle (m : Nat) : (rig m).clock=clock (S m) :=
  GuardThread.freeClock source (S m) ((rig m).p*(rig m).D)

theorem fixedPeriod (m : Nat) : (rig m).socket.period=2^15 := by
  have a : (3:Nat)≤Nat.log2 11 := (Nat.le_log2 (by decide)).mpr (by decide)
  have b : Nat.log2 11<4 := (Nat.log2_lt (by decide)).mpr (by decide)
  have g : (rig m).socket.halves=11 := by
    change ((Queue.Fast.raw source).length+1)/2=11
    decide
  rw [GuardFork.Socket.period,GuardFork.Socket.power,g,show Nat.log2 11=3 by omega]

theorem upper (k : Nat) (w : Word) : age k w<2^(k+w.length+3) := by
  have u := (Queue.Binary.bounds w).2
  rw [age,Nat.add_assoc,Nat.pow_add]
  apply Nat.mul_lt_mul_of_pos_left _ (Nat.two_pow_pos _)
  rw [show w.length+3=w.length+1+2 by omega,Nat.pow_add,show 2^2=4 by decide]
  omega

theorem lower (k : Nat) (w : Word) : 2^(k+w.length+1)≤age k w := by
  have u := (Queue.Binary.bounds w).1
  rw [age,Nat.add_assoc,Nat.pow_add,Nat.pow_succ]
  exact Nat.mul_le_mul_left _ (by omega)

theorem later (n : Nat) (p : 0<n) : origin n<target n := by
  apply Nat.lt_of_lt_of_le (upper 0 _)
  apply Nat.le_trans _ (lower _ _)
  rw [load.length,zeros,List.length_replicate]
  exact Nat.pow_le_pow_right (by decide) (by unfold K;omega)

theorem offset (w : Word) :
    age 0 (code w)+D w.length=
      ((plan w.length).t+Q^front w.length*inc w)+target (N w.length) := by
  have := later (N w.length) (by have := delay w.length;omega)
  rw [computed,D,wait]
  omega

theorem contact (c : Queue.Fast.Clock) (n p t : Nat) (l : 0<n) (e : p%4=1) :
    c.row (bias c (K n)+p*(t+target n)) (c.tap (K n+1))=(!raw c (K n) (p*t)) := by
  obtain ⟨z,b,g⟩ := GuardBatch.factor (K n) p e false (zeros (n-1))
  have a : zeros n=false::zeros (n-1) := by
    conv => lhs;rw [show n=n-1+1 by omega]
    exact List.replicate_succ
  rw [target,a,Nat.mul_add,b,←Nat.add_assoc,←Nat.add_assoc,c.stride,
    g,show decide ((!false).toNat=1)=true from rfl,Bool.xor_true]
  rfl

theorem value (w : Word) :
    (rig w.length).bit (code w)=(!paint w.length (padding w.length) (plan w.length) (inc w)) := by
  let m := w.length
  have this : 0<N m := by have := delay m;omega
  rw [Rail.bit,Rail.latch,idle]
  change (clock (S m)).row (bias _ (K (N m))+(plan m).p*(age 0 (code w)+D w.length))
    ((clock (S m)).tap (K (N m)+1))=_
  rw [offset,contact _ _ _ _ this (accepted m).2.1]
  rfl

theorem calibrated (w : Word) :
    (rig w.length).bit (code w)=false ↔ stops (code w) := by
  obtain ⟨u,v⟩ := restricted w
  obtain ⟨_,_,_,a,b⟩ := accepted w.length
  rw [value,exact,←v]
  by_cases h : inc w=0
  · rw [h,a];decide
  rw [b _ (by omega) u];simp [h]

end Rule30.Copper.GuardBobbin
