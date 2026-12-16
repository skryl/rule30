import Rule30.CopperFuguePrefix

/-! An eight-bit tile carries its bits on one side and the concatenation of the corresponding fixed appendants on the other. One list of tiles suffices. There are 256 tile types and no evolving queue in the encoder. -/
namespace Rule30.Copper.Fugue
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass hiding clock base
open Queue.Binary (age body parse elapsed Move)
open Queue.Fast (Clock shape)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Dial
open Queue.Flare
open Mill (base trace double)
open Mill.Socket (Hit Quiet deadline)
open Queue.Flare.Drift.Meet (station)
open Pulse (Word)
open Ruler (frame)
open Track.Latch (initial seed table Emitter)
open GuardFork (Socket)
open Track (Lane Sym)
open Track.Mirror (X Y Letter extra)
open Track.Latch.Script (alphabet controller)
open Loom (address fires)
open Track (Triple High)

set_option Elab.async false
set_option maxRecDepth 6200

abbrev Tile := {w : Word // w.length=8}
abbrev Ticket := List Tile
def top (w : Tile) := w.val
def foot (P : Word) (w : Tile) := Code.emit (p:=table P) (0 : Fin 8) w.val
def heads (x : Ticket) := x.flatMap top
def records (P : Word) (x : Ticket) := x.flatMap (foot P)
def terminal := Weave.input [false]
def left (x : Ticket) := heads x++terminal
def right (P : Word) (u : Word) (x : Ticket) := u++records P x
def accepted (P : Word) (u : Word) (x : Ticket) := left x=right P u x

theorem size (x : Ticket) : (heads x).length=8*x.length := by
  induction x with
  | nil => rfl
  | cons w x ih =>
    rw [heads,List.flatMap_cons,List.length_append,←heads,ih,top,w.property,List.length_cons]
    omega

theorem blocks (u : Word) {n : Nat} (l : u.length=8*n) :
    ∃x : Ticket,heads x=u ∧ x.length=n := by
  induction n generalizing u with
  | zero =>
    rw [Nat.mul_zero] at l
    exact ⟨[],(List.length_eq_zero_iff.mp l).symm,rfl⟩
  | succ n ih =>
    rw [Nat.mul_succ] at l
    let a : Tile := ⟨u.take 8,by rw [List.length_take];omega⟩
    obtain ⟨x,h,c⟩ := ih (u.drop 8) (by rw [List.length_drop];omega)
    refine ⟨a::x,?_,by rw [List.length_cons,c]⟩
    rw [heads,List.flatMap_cons,←heads,h]
    exact List.take_append_drop _ _

theorem emits (P : Word) (x : Ticket) :
    records P x=Code.emit (p:=table P) (0 : Fin 8) (heads x) := by
  induction x with
  | nil => rfl
  | cons w x ih =>
    rw [records,List.flatMap_cons,←records,heads,List.flatMap_cons,ih,Eight.emit.append,
      top,w.property,show Code.shift (p:=table P) (0 : Fin 8) 8=(0 : Fin 8) from
        Fin.ext (by change (0+8)%8=(0:Nat);decide)]
    rfl

theorem verifies {P v : Word} {H : Prop} (e : Emitter P v H) (x : Ticket) :
    accepted P (Weave.input v) x ↔
      heads x=history (initial P v) (8*x.length) ∧
      iterateSource CTS.next (initial P v) (8*x.length)=seed P := by
  have h := check (initial P v) e.ongoing (heads x) terminal
  rw [size] at h
  rw [accepted,left,right,emits]
  refine h.trans (and_congr_right fun _ => ?_)
  constructor
  · intro a
    apply Piano.config _ a.symm
    rw [Track.Latch.Clock.phase e,Nat.mul_mod_right]
    rfl
  intro b
  rw [b];rfl

end Rule30.Copper.Fugue
