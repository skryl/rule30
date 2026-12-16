import Rule30.TrackChimeFuseCode

namespace Rule30.TrackChime.Fuse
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

/-! The only data-dependent cells are in these disjoint
548-site blocks. Every change is a selected cell. -/

def contact (t : Bool) (i : Nat) :=
  if t ∧ i<139 ∧ i%4=2 then false else Steer.base (77+↑i)
def tile (t : Bool) : Word := List.ofFn (fun j : Fin 548 => contact t j.val)
def guard (i : Nat) :=
  if i<60 then Steer.base (77+↑i) else (Steer.body true).testBit (i-60)
def cap : Word := List.ofFn (fun j : Fin 92 => guard j.val)
def blocks : Word → Word
  | [] => cap
  | t::v => tile t ++ blocks v
def changed : List Nat := [14,18,22,26,30,34,62,74,82,90,102,106,110,118,122,138]

theorem tile_size (t : Bool) : (tile t).length=548 := List.length_ofFn
theorem cap_size : cap.length=92 := List.length_ofFn

theorem exact_sites : ∀j : Fin 548,
    contact false j.val≠contact true j.val ↔ j.val∈changed := by
  decide +kernel

theorem switched : changed.length=16 ∧ changed.Nodup ∧
    changed.all (fun i => decide (i%4=2 ∧ i<139))=true := by decide +kernel

theorem read_tile (t : Bool) : sel (tile t)=selector t := by
  have v : ∀a : Bool,∀j : Fin 137,contact a (4*j.val+2)=
      (if a then 0xbd3a0bf2f46a1dc17b3b0b64e800000000
            else 0xbd3a0bf2f46a1dc17b3b0b64ec6e5481f8 : Nat).testBit j.val :=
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
  by_cases h : i<23
  · rw [dif_pos (by omega),dif_pos h]
    exact congrArg some ((by decide +kernel : ∀j : Fin 23,
      guard (4*j.val+2)=(0xe01f8:Nat).testBit j.val) ⟨i,h⟩)
  rw [dif_neg (by omega),dif_neg h]

def plates (v : Word) := write (sel (blocks v))

theorem block_size (v : Word) : (blocks v).length=548*v.length+92 := by
  induction v with
  | nil => exact cap_size
  | cons t v ih => rw [blocks,List.length_append,tile_size,ih,List.length_cons];omega

theorem prepend (t : Bool) (v : Word) : plates (t::v)=write (selector t)++plates v := by
  rw [plates,blocks,Rally.sel_append _ _ (by rw [tile_size]),read_tile,split];rfl

theorem output_size (v : Word) : (plates v).length+528*pop v=2480*v.length+320 := by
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

end Rule30.TrackChime.Fuse
