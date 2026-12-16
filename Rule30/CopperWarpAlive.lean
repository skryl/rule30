import Rule30.CopperWarpSchedule

/-! Both stop and continue branches have enough genuine launches. Only the first two live controller passes enter the bound. -/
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

namespace Assembly
variable (y : Assembly Q)

theorem second : iterateSource (Track.step y.c) y.w 2≠[] := by
  change Track.step y.c (Track.step y.c y.w)≠[]
  rw [c,w,(Weave.Counter.grow y.p _ _ y.fits y.active).step]
  have z := Weave.Counter.room _ _ y.fits
  cases t : jump (order y.p y.s.pc) y.s with
  | true =>
    rw [(Weave.Counter.zeroExit y.p _ _ z t).step]
    exact Weave.Counter.present _ _
  | false =>
    rw [(Weave.Counter.enter y.p _ _ z t).step,←List.length_pos_iff,pack,Weave.Index.array_length]
    exact Weave.Counter.positive _

theorem amplification :
    2*y.ix≤8*((y.w.length+1)*y.a.capacity y.c^2*y.a.size y.c) := by
  have m := Nat.mul_le_mul_left (y.n*y.cap) y.enough
  rw [Nat.mul_comm _ 66] at m
  rw [ix,Nat.mul_assoc 256,Nat.mul_right_comm (y.w.length+1),w,Weave.Counter.encode,
    pack,Weave.Index.array_length,←n,Nat.pow_two,←Nat.mul_assoc y.n,←cap]
  omega

theorem ongoing : live y.table y.initial (2*y.ix) := by
  have f := y.a.amplified y.c (Weave.Counter.nonempty y.p) y.safe 2 y.second (fun _ => y.mode)
  intro i l h
  have b := Nat.le_trans y.amplification (f.time h)
  omega

theorem large : 2048*(width y.k+1)≤y.ix := by
  have z := Nat.mul_le_mul_left (256*y.n) y.enough
  have h := y.total
  rw [Nat.mul_comm 2048]
  unfold ix;omega

theorem initialSize : y.initial.length+4≤y.ix := by
  have z := Nat.mul_le_mul_left (256*y.n) y.enough
  have a := y.total
  have b := y.small
  change (Weave.input y.packed).length+4≤_
  rw [Weave.length,ix]
  omega

theorem candidate (d : Nat) : (y.line d).lead≤2*y.ix := by
  change 117*(build y.cmd).length+6≤_
  rw [length,y.widthOnly]
  have := y.large
  have z := Weave.Counter.positive y.k
  omega

end Assembly

end Rule30.Copper.Warp
