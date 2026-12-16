import Rule30.TrackChimePulse137Code

namespace Rule30.TrackChime.Pulse137
open Rule30.DoubleRelay.Bobbin.Track hiding frame
open Rule30.DoubleRelay.Bobbin
open Rule30.HiddenTile.Ivy.Fifo (Word)
open Rule30.Quick.Seven.Library
open Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 1024
set_option maxRecDepth 6000
open Weave (Machine State)
open Rally (sel spread)
open FanIn (pop Spike)

/-! One independently set raw cell per 548-site block.
It is also a selected digit in the literal Latch word. -/

def contact (t : Bool) (i : Nat) :=
  if t ∧ i=210 then true else Steer.base (28+↑i)
def tile (t : Bool) : Word := List.ofFn (fun j : Fin 548 => contact t j.val)
def guard (i : Nat) :=
  if i<109 then Steer.base (28+↑i) else (Steer.body true).testBit (i-109)
def cap : Word := List.ofFn (fun j : Fin 144 => guard j.val)
def blocks : Word → Word
  | [] => cap
  | t::v => tile t ++ blocks v
def changed : List Nat := [210]

theorem tile_size (t : Bool) : (tile t).length=548 := List.length_ofFn
theorem cap_size : cap.length=144 := List.length_ofFn

theorem exact_sites : ∀j : Fin 548,
    contact false j.val≠contact true j.val ↔ j.val∈changed := by
  decide +kernel

theorem switched : changed.length=1 ∧ changed.Nodup ∧
    changed.all (fun i => decide (i%4=2 ∧ i<548))=true := by decide +kernel

theorem read_tile (t : Bool) : sel (tile t)=selector t := by
  have v : ∀a : Bool,∀j : Fin 137,contact a (4*j.val+2)=
      (if a then 0xa40fc2f4e82fcbd1a87715ecec2d93b1b9
            else 0xa40fc2f4e82fcbd1a87705ecec2d93b1b9 : Nat).testBit j.val :=
    by decide +kernel
  apply List.ext_getElem?
  intro i
  rw [sel,pick_at_of_pos (by decide),tile,selector,packed,List.getElem?_ofFn,List.getElem?_ofFn]
  by_cases h : i<137
  · rw [dif_pos (by omega),dif_pos h]
    exact congrArg some (v t ⟨i,h⟩)
  rw [dif_neg (by omega),dif_neg h]

theorem read_cap : sel cap=tailBits := by
  apply List.ext_getElem?
  intro i
  rw [sel,pick_at_of_pos (by decide),cap,tailBits,packed,List.getElem?_ofFn,List.getElem?_ofFn]
  by_cases h : i<36
  · rw [dif_pos (by omega),dif_pos h]
    exact congrArg some ((by decide +kernel : ∀j : Fin 36,
      guard (4*j.val+2)=(0x67d93b1b9:Nat).testBit j.val) ⟨i,h⟩)
  rw [dif_neg (by omega),dif_neg h]

def plates (v : Word) := write (sel (blocks v))

theorem block_size (v : Word) : (blocks v).length=548*v.length+144 := by
  induction v with
  | nil => exact cap_size
  | cons t v ih => rw [blocks,List.length_append,tile_size,ih,List.length_cons];omega

theorem prepend (t : Bool) (v : Word) : plates (t::v)=write (selector t)++plates v := by
  rw [plates,blocks,Rally.sel_append _ _ (by rw [tile_size]),read_tile,split];rfl

theorem output_size (v : Word) : (plates v).length=9864*v.length+2913+137*pop v := by
  induction v with
  | nil => rw [plates,blocks,read_cap,tail_size];rfl
  | cons t v ih =>
    rw [prepend,List.length_append,List.length_cons,pop]
    have := mass t
    omega

theorem output_clear (v : Word) : Clear 0 (plates v) := by
  induction v with
  | nil => rw [plates,blocks,read_cap];exact tail_check
  | cons t v ih => rw [prepend];exact join (checked t) (by have := mass t;omega) ih



end Rule30.TrackChime.Pulse137
