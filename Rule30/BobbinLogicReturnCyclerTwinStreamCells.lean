import Rule30.BobbinLogicReturnCyclerTwinStreamCopies

/-! The next part of the run either preserves a copy of the bank
up to complement or writes one label per entry of another copy.
Any number of these operations can run in parallel. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Stream.Parallel
open HiddenTile.Ivy.Fifo (Word)
open Drift (Sends flat)
open Reel (ticks)
set_option Elab.async false
set_option maxRecDepth 32000
set_option maxHeartbeats 6000000

def invert (v : Word) : Word := v.map fun b => !b
def zeros (n : Nat) : Tape := List.replicate n 0
def row (d : Digit) := collapse.take 62++[d-3]

theorem twice (v : Word) : invert (invert v)=v := by
  induction v with
  | nil => rfl
  | cons b v ih =>
    simp only [invert,List.map_cons,Bool.not_not] at ih ⊢
    rw [ih]

theorem uniform (d : Digit) (b : Bool) :
    Sends (row d) [numeral b] (row d) [d] := by
  apply Reel.sound
  decide +revert +kernel

theorem train (d : Digit) (v : Word) :
    Sends (row d) (bank v) (row d) (ticks d v.length) := by
  induction v with
  | nil => exact Sends.empty _
  | cons b v ih => exact (uniform d b).join ih

theorem flipBit (b : Bool) (n : Nat) (l : n=35 ∨ n=63) :
    Sends (zeros n) [numeral b] (zeros n) [numeral (!b)] := by
  apply Reel.sound
  rcases l with rfl|rfl <;> cases b <;> decide +kernel

theorem flip (n : Nat) (l : n=35 ∨ n=63) (v : Word) :
    Sends (zeros n) (bank v) (zeros n) (bank (invert v)) := by
  induction v with
  | nil => exact Sends.empty _
  | cons b v ih => exact (flipBit b n l).join ih

inductive Cell where
  | fixed (t : Tape)
  | count (d : Digit)
  | live
  | join (a b : Cell)

def material (v : Word) : Cell → Tape
  | .fixed u => u
  | .count d => ticks d v.length
  | .live => bank (invert v)
  | .join a b => material v a++material v b

def wrapBank (p : Tape) : Template :=
  .append (.append (.text (Drift.convert (flat 63) p [])) .copy)
    (.text (Drift.convert p (flat 63) []))

def template : Cell → Template
  | .fixed u => .text (Drift.deposit 63 u)
  | .count d => wrapBank (row d)
  | .live => wrapBank (zeros 63)
  | .join a b => .append (template a) (template b)

theorem wrapped {v : Word} {p u : Tape} (l : p.length=63)
    (i : Sends p (bank v) p u) :
    Sends (flat 63) (render v (wrapBank p)) (flat 63) u := by
  have g : (flat 63).length=p.length := l.symm
  have h := ((Drift.realizes _ _ [] g).join i).join (Drift.realizes _ _ [] g.symm)
  rw [List.nil_append,List.append_nil] at h
  exact h

theorem produce (v : Word) (c : Cell) :
    Sends (flat 63) (render v (template c)) (flat 63) (material v c) := by
  induction c with
  | fixed u => exact Drift.deposit_ok _ _
  | count d => exact wrapped (p:=row d) rfl (train d v)
  | live => exact wrapped (p:=zeros 63) rfl (flip 63 (Or.inr rfl) v)
  | join a b ia ib => exact ia.join ib

def program (c : Cell) : Template :=
  .append (.text (Drift.convert (0::flat 62) (flat 63) [])) (template c)

theorem turnOver (v : Word) (c : Cell) :
    turns ⟨0,render v (program c)⟩ 63=⟨4,material v c⟩ := by
  have l : (0::flat 62).length=(flat 63).length := rfl
  have h := (Drift.realizes _ _ [] l).join (produce v c)
  rw [List.nil_append] at h
  have j : Sends (0::flat 62) (render v (program c)) (flat 63) (material v c) := h
  have i := Scale.closes (p:=0) (q:=4) (i:=0::flat 62)
    (a:=render v (program c)) (by rw [j.1];rfl)
  rw [j.2] at i
  exact i

def rawInput (c : Cell) := build (program c)

theorem installed (c : Cell) (v w : Word) :
    turns (scan 0 (rawInput c v w)) (5*w.length+63)=⟨4,material (run v w) c⟩ := by
  rw [rawInput,turns.add,computed,turnOver]

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Stream.Parallel
