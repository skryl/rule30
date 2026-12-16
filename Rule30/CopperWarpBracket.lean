import Rule30.CopperWarpAlive

/-! The growth output already exists on the binary queue before the Switch evaluates it. Even the first pulse, when present, precedes the later shared visit. -/
namespace Rule30.Copper.Warp
open ForwardLoom.Switch
open Rule30.Copper.Weft (board padded tick place date count scriptSize)
open ForwardLoom.Toggle (atSite)
open Rotor.Front.Pair.Compass.Queue.Flare (site bit same)
open Rule30.Copper.Weft (Script)
open Rule30.Copper.Skein (pin)
open Rotor.Front.Pair.Compass hiding base ray
open Queue.Fast (Clock raw shape)
open Queue.Flare (Base inspect interior)
open Queue.Binary (age parse elapsed)
open Queue.Flare.Focus.Path (live)
open Ruler (frame)
open HiddenTile.Ivy.Fifo (Word)
open ForwardLoom.Toggle (join ray plain)
open Queue.Dial
set_option Elab.async false
open DoubleRelay.Bobbin
open Weave.Counter (Program Cell controller width chosen pack order stopping jump Fits)
set_option maxRecDepth 4096
variable {Q : Type}

private theorem ahead (i : Nat) (w : Word) {n : Nat} (h : i+w.length+4≤n) : age i w<2^n := by
  apply Nat.lt_of_lt_of_le _ (Nat.pow_le_pow_right (by decide) h)
  rw [Nat.add_assoc,Nat.pow_add,age]
  apply Nat.mul_lt_mul_of_pos_left _ (Nat.two_pow_pos _)
  rw [show w.length+4=w.length+1+3 by omega,Nat.pow_add 2 (w.length+1) 3,
    show (2:Nat)^3=8 by decide]
  have := (Queue.Binary.bounds w).2
  omega

namespace Assembly
variable (y : Assembly Q)
def rate := Seal.period y.table y.initial
def delay := y.rate*2^y.ix
def arm := y.line y.delay
def last := 2*y.ix

theorem ratePos : 0<y.rate := Nat.two_pow_pos _

theorem written : y.arm.rig.visit y.steps<y.delay := by
  change y.rate*elapsed y.table y.initial y.steps<_
  apply Nat.mul_lt_mul_of_pos_left _ y.ratePos
  rw [elapsed,y.generation.1]
  exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) (ahead _ _ y.window)

theorem roomTime : 1000000*y.delay≤y.arm.rig.visit y.last := by
  have l : 20≤y.ix := by have := y.large;omega
  have m : 2^(y.ix+20)≤2^y.last :=
    Nat.pow_le_pow_right (by decide) (by unfold last;omega)
  rw [Nat.pow_add,show (2:Nat)^20=1048576 by decide] at m
  change 1000000*y.delay≤y.rate*elapsed y.table y.initial y.last
  rw [delay,Nat.mul_left_comm]
  apply Nat.mul_le_mul_left
  have d := ahead 0 y.initial (show 0+y.initial.length+4≤y.ix by rw [Nat.zero_add];exact y.initialSize)
  have h : 2^y.last≤age y.last (Queue.Flare.Focus.Path.state y.table y.initial y.last).tape :=
    Nat.le_mul_of_pos_right _ (by omega)
  unfold elapsed
  omega

theorem early : y.arm.rig.span+15<y.arm.rig.visit y.last := by
  apply Nat.lt_of_lt_of_le _ y.roomTime
  have t : y.ix<y.delay :=
    Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.le_mul_of_pos_left _ y.ratePos)
  change y.delay+duration (build y.cmd++Weft.idle (22*(y.delay+1))).length+15<_
  rw [List.length_append,Weft.idleSize,length,y.widthOnly,duration,coast]
  have := y.large
  omega

theorem stageTimes :
    y.arm.rig.visit y.steps<y.arm.test y.stage.length ∧
    y.arm.test y.stage.length<y.arm.contact ∧
    y.arm.contact<y.arm.rig.span+15 ∧ y.arm.rig.span+15<y.arm.rig.visit y.last := by
  refine ⟨?_,?_,by have := y.arm.after;omega,y.early⟩
  · have d := y.written
    change y.arm.rig.visit y.steps<y.delay+_
    omega
  change y.delay+78*(4*y.stage.length)<y.delay+78*(build y.cmd).length
  rw [length,cmd,script,List.length_append,List.length_singleton,stage]
  omega

end Assembly

end Rule30.Copper.Warp
