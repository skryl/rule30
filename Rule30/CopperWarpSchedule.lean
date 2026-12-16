import Rule30.CopperWarpCost

/-! The actual first synchronization of the compiled controller and its width-only upper timing bound. -/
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
def n := (width y.k+1)*y.a.size y.c
def cap := y.a.capacity y.c
def ix := 256*y.n*y.cap
def packed := y.a.input y.c y.w
def h := y.a.h+2
def steps := Track.Timing.commands y.payload y.packed y.h
def fresh := Track.Select y.payload y.packed y.h

theorem enough : 66≤y.cap := by
  unfold cap
  have := y.a.base
  have := y.a.capacity_min y.c
  omega

theorem memory : 8*y.a.B≤y.n := by
  have := y.enough
  have d := Nat.mul_le_mul_left (16*y.a.B) this
  change 16*y.a.B*66≤y.a.size y.c at d
  unfold n
  rw [Nat.succ_mul (width y.k)]
  omega

theorem total : (width y.k+1)*2048≤y.n := by
  apply Nat.mul_le_mul_left
  exact Nat.le_trans (by decide : 2048≤16*2*66)
    (Nat.mul_le_mul (Nat.mul_le_mul_left _ y.a.base) y.enough)

theorem small : y.packed.length≤2*y.n := by
  have t := y.a.input_bound y.c y.w
  rw [w,Weave.Counter.encode,pack,Weave.Index.array_length] at t
  unfold packed w Weave.Counter.encode pack n
  apply Nat.le_trans t
  rw [Nat.mul_left_comm]
  apply Nat.mul_le_mul_left
  have d := Nat.mul_le_mul_left (16*y.a.B) y.enough
  change 16*y.a.B*66≤y.a.size y.c at d
  omega

theorem grid : 8*y.a.B=2^(y.h+2) ∧ 4*y.a.B=2^(y.h+1) := by
  rw [h,Track.Alphabet.B,show y.a.h+2+2=y.a.h+1+3 by omega,
    show y.a.h+2+1=y.a.h+1+2 by omega,Nat.pow_add 2 (y.a.h+1) 3,
    Nat.pow_add 2 (y.a.h+1) 2]
  exact ⟨Nat.mul_comm _ _,Nat.mul_comm _ _⟩

theorem window : y.steps+(Weave.input y.fresh).length+4≤y.ix := by
  rw [Weave.length]
  apply budget _ _ _ _ _ (by rw [←y.grid.1];exact y.memory) y.small _ y.enough
  rw [payload,y.a.program_length,Track.Alphabet.size,←y.grid.1,Nat.mul_right_comm _ y.cap 2,
    show 8*y.a.B*2=16*y.a.B by omega]
  rfl

theorem generation :
    Queue.Flare.Focus.Path.state y.table y.initial y.steps=
      CTS.initial y.table (Weave.input y.fresh) ∧
    y.a.Represents y.c (Track.step y.c y.w) y.fresh := by
  have r : Track.Ready y.c y.w :=
    y.safe 0 (Weave.Counter.present _ _)
  have u := Track.initial r.1
  obtain ⟨t,f,g⟩ := Track.trace y.c (y.a.extra y.c) (Weave.Counter.nonempty y.p) r u
  have m : (Track.entry y.c y.w).stride y.a.B=2^(y.h+2) := by
    rw [Track.entry,y.mode];exact y.grid.1
  have z : (Track.entry y.c y.w).offset y.a.B=2^(y.h+1) := by
    rw [Track.entry,y.mode];exact y.grid.2
  have d := y.a.end_offset y.c f
  rw [m,z] at d
  have b : 0<y.payload.length := by
    rw [payload,y.a.program_length];exact y.a.size_pos _
  refine ⟨Track.Timing.reached y.payload y.packed y.h b (Track.finish_mod d),?_⟩
  have l : Track.kind y.c y.w≠.halt := by rw [y.mode];decide
  have e := y.a.scan_live y.c f ((Track.entry_live _ _).mpr l)
  rw [Track.Alphabet.scan,m,z] at e
  refine ⟨_,g l,?_⟩
  rw [fresh,Track.Select,packed,Track.Alphabet.input,e,Track.Alphabet.raw,Track.Alphabet.restore,payload]

end Assembly

end Rule30.Copper.Warp
