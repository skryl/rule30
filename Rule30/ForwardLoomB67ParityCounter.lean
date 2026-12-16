import Rule30.ForwardLoomB67ParityFork

namespace Rule30.ForwardLoom.B67.Parity
open Rule30.HiddenTile.Ivy.Fifo (Word)
open Rule30.DoubleRelay.Bobbin
open Rule30.DoubleRelay.Bobbin.Track
open Bobbin.Dispatch (parity)
set_option Elab.async false

/-! The midpoint of every compiled payload is high. It falls on the
odd, junk lane. The live branch restores the exact original raw tape,
including its guards and the final letter, and resumes at phase 0. -/

def half {α : Type} (a : Alphabet α) (c : Controller α) := 8*a.B*a.capacity c

theorem middle {α : Type} (a : Alphabet α) (c : Controller α) :
    Pulse (a.program c) (half a c) (half a c) := by
  refine ⟨?_,Nat.le_refl _,?_⟩
  · rw [a.program_length,Alphabet.size,half,←Nat.mul_assoc,←Nat.mul_assoc]
  have t := a.read c (l:=.odd) (s:=.junk) rfl
  rw [Lane.addr,show a.place .junk=0 from rfl,Nat.zero_mod,Nat.sub_zero,
      Nat.add_mod_right,Nat.mod_eq_of_lt (Lane.bound .odd a.base),
      Alphabet.payload,show live .odd=true by rfl,if_pos rfl] at t
  have h : a.capacity c<a.room c .odd := by
    change a.capacity c+1 ≤ a.room c .odd
    rw [Alphabet.room,Nat.le_div_iff_mul_le (Lane.positive .odd a.base)]
    change (a.capacity c+1)*(8*a.B) ≤ 16*a.B*a.capacity c
    have v := a.capacity_min c
    rw [Nat.mul_comm,show 16*a.B=(8*a.B)*2 by omega,Nat.mul_assoc (8*a.B) 2]
    exact Nat.mul_le_mul_left (8*a.B) (show a.capacity c+1 ≤ 2*a.capacity c by omega)
  have e := pick_at_of_pos (Lane.positive .odd a.base) (Lane.offset .odd a.B)
    (a.program c) (a.capacity c)
  rw [t,List.getElem?_replicate_of_lt h,show Lane.offset .odd a.B=0 by rfl,Nat.add_zero] at e
  exact e.symm

open Weave.Counter (Program)
variable {n : Nat} (p : Program (Fin n)) (s : Two.Config (Fin n))

def unit := half (Weave.Counter.Small.symbols n) (Weave.Counter.Small.machine p)

theorem center : Pulse (Binary.payload p) (unit p) (unit p) :=
  middle (Weave.Counter.Small.symbols n) (Weave.Counter.Small.machine p)

def raw :=
  (Weave.Counter.Small.symbols n).tape (Weave.Counter.Small.machine p) [true]
    (mark true (Weave.Counter.Small.input s) ++ [.last])

theorem target : (raw p s).flatMap (emit (Binary.payload p))=Binary.word p s :=
  Alphabet.restore _ _ _ _

def queue (h : Nat) (w : Word) :=
  gated (unit p) h (unit p) w (raw p s)

variable {h : Nat} {w : Word}

theorem returns (g : Fits (unit p) h w.length) (a : parity w=false) :
    (machine (Binary.payload p)).state (false,queue p s h w) (2+(h+2))=
      (false,Binary.word p s) := by
  rw [queue,fork (center p) g,a,choose,if_neg (by decide),target]

theorem clears (g : Fits (unit p) h w.length) (a : parity w=true) :
    (machine (Binary.payload p)).state (false,queue p s h w) (2+(h+2))=
      (false,Z (raw p s).length) := by
  rw [queue,fork (center p) g,a,choose,if_pos rfl,Alphabet.zero_emit]

theorem resume (g : Fits (unit p) h w.length) (a : parity w=false) :
    ∃t,iterateSource CTS.next
      (CTS.initial (Binary.source p) (Weave.input (queue p s h w))) t =
      CTS.initial (Binary.source p) (Binary.input p s) := by
  refine ⟨Rule30.DoubleRelay.Bobbin.Weave.clock (machine (Binary.payload p)).compile (false,queue p s h w)
    (2+(h+2)),?_⟩
  have e := (machine (Binary.payload p)).reached (false,queue p s h w) (2+(h+2))
  rw [returns p s g a] at e
  exact e

theorem counter (g : Fits (unit p) h w.length) :
    Halts CTS.next CTS.halted (CTS.initial (Binary.source p) (Weave.input (queue p s h w))) ↔
      parity w=true ∨ Halts (Two.step p) (Two.stopped p) s := by
  have e := outcome (center p) g (raw p s)
  rw [target,Binary.compiled] at e
  exact e

end Rule30.ForwardLoom.B67.Parity
