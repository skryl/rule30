import Rule30.QueueDialPortalRun

/-! A physical trial accepts any known rank whose live head is the parity of the input labels. The dwell coefficient uses only lengths. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Portal
open Pulse (Word)
open Fast (Clock raw shape)
open Ruler (frame)
open Flare.Focus.Path (live)
open Binary (age parse Move elapsed)
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track (machine thin)
open DoubleRelay.Bobbin.Track.Timing (ten warning)
open QueueVeto.FuseTrack (Trial Ready)
open TrackSignal (atRank)
local notation "program" => TrackSignal.table
local notation "tapeAt" => HiddenTile.Ivy.Fifo.line
local notation "input" => Weave.input
set_option maxRecDepth 4200
set_option maxHeartbeats 180000
open ForwardLoom.B67.Parity (pair leaves tile stride)
local notation "vote" => ForwardLoom.Bobbin.Dispatch.parity
local notation "pulse" => ForwardLoom.B67.Parity.Pulse
local notation "fits" => ForwardLoom.B67.Parity.Fits
local notation "encode" => ForwardLoom.B67.Parity.code
local notation "zeros" => Track.Z


structure Test where
  P : Word
  W : Word
  x : Word
  k : Nat

namespace Test
variable (a : Test)

def tape := (atRank a.P a.W a.k).tape
def Valid := 10≤a.k ∧ a.tape.head?=some (vote a.x)
def epoch := age 0 (input a.W)
def cap := (input a.W).length+4+a.k*((raw (program a.P)).length-1)
def U := 2^(a.cap+4)+a.x.length
def scale := 4*(a.U*a.k)+4*a.U+7+2*Parity.weight a.x
def board : QueueVeto.FuseTrack.Trial := ⟨a.P,a.W,a.k,2^a.k*a.scale-a.epoch⟩
def launch := timing a.U (program a.P) (input a.W) a.k
def turns := (4*a.U+7+2*Parity.weight a.x-(2*Binary.body a.tape+5))/4
def lag := 2^a.k*(4*a.turns+1)

theorem moving (h : a.Valid) : live (program a.P) (input a.W) (a.k+1) := by
  intro i l e
  have y : (atRank a.P a.W i).tape=[] := e
  have z := Track.Timing.sticky y (a.k-i)
  rw [atRank,←Code.plus,Nat.add_sub_of_le (by omega : i≤a.k)] at z
  have f := h.2
  rw [tape,atRank,z] at f;contradiction

theorem current (h : a.Valid) : live (program a.P) (input a.W) a.k :=
  fun i l => a.moving h i (by omega)

theorem bound : a.epoch.log2≤(input a.W).length+4 := by
  have y := (Binary.bounds (input a.W)).2
  have z := Nat.two_pow_pos (input a.W).length
  rw [Nat.pow_succ] at y
  have d : a.epoch<2^((input a.W).length+4) := by
    rw [epoch,age,Nat.pow_zero,Nat.one_mul,Nat.pow_add,show 2^4=16 from rfl];omega
  exact Nat.le_of_lt (Nat.log2_lt (by unfold epoch age;rw [Nat.pow_zero,Nat.one_mul];omega) |>.mpr d)

theorem small (h : a.Valid) : Binary.body a.tape<a.U := by
  have y := (Binary.reaches (c:=a.board.clock) rfl (a.current h)).2.2
  change a.tape.length≤a.epoch.log2+_ at y
  have l : a.tape.length≤a.cap := by have := a.bound;unfold cap;omega
  have g := Nat.pow_le_pow_right (by decide : 0<2) (by omega : a.tape.length+1≤a.cap+4)
  have d := (Binary.bounds a.tape).2
  unfold U;omega

theorem count (h : a.Valid) :
    2*Binary.body a.tape+5+4*a.turns=4*a.U+7+2*Parity.weight a.x := by
  have u := a.small h
  obtain ⟨w,z⟩ := List.head?_eq_some_iff.mp h.2
  rw [z,Binary.body,parity] at u
  rw [turns,z,Binary.body,parity,Parity.odd]
  rw [Parity.odd] at u
  by_cases e : Parity.weight a.x%2=1
  · rw [decide_eq_true e,Bool.toNat_true] at *;omega
  rw [decide_eq_false e,Bool.toNat_false] at *;omega

theorem interior (h : a.Valid) : a.lag<extra a.U a.k := by
  apply Nat.mul_lt_mul_of_pos_left _ (Nat.two_pow_pos a.k)
  have y := a.count h
  have z := Nat.mul_le_mul_left a.U (show 10≤a.k+2 by have := h.1;omega)
  have l := Parity.bound a.x
  have w : a.x.length≤a.U := Nat.le_add_left _ _
  have := a.small h
  omega

end Test

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Portal
