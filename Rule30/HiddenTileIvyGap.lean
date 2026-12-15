import Rule30.HiddenTileIvyBit
import Rule30.Plan.Pass

/-! A two-rule source with a generated one behind an arbitrary
even positive number of zeros. The second phase is marked.
Its appendant selects renewal or exhaustion. -/
namespace Rule30.HiddenTile.Ivy.Gap
open CTS (Program)
open Twig (Feed)
open Willow (Slot)
open Fifo (Word)

def zeros (n : Nat) := 2*n+2
def last (n : Nat) := zeros n+1
def span (n : Nat) := last n+1
def phase (n k : Nat) := k%span n

def payload (m : Nat) : Word := List.replicate m false ++ [true]
def program (n : Nat) (keep : Bool) : Program where
  size := 2
  positive := by decide
  rules i := if i.val=0 then payload (zeros n) else if keep then [true] else []

def target (n : Nat) (keep : Bool) : Plan.Target where
  prog := program n keep
  mark := ⟨1,by exact (by decide : 1<2)⟩
  width := last n
  expands := by unfold last zeros;omega
  fits := by
    intro i
    change (if i.val=0 then payload (zeros n) else if keep then [true] else ([] : Word)).length≤_
    split
    · simp [payload,last]
    split <;> simp [last]

def header (b : Bool) := Willow.pair b true
def control (n : Nat) (keep : Bool) : Feed := fun k i =>
  if phase n k=0 then (if i=3 then 1 else 0)
  else if phase n k=last n then (if i=2 ∧ keep=true then 3 else 0)
  else if i=1 then (if phase n k=zeros n then 2 else 1) else 0

def good (n k : Nat) (i : Slot) :=
  i=0 ∨ (phase n k=0 ∧ (i=1 ∨ i=3)) ∨
  (0<phase n k ∧ phase n k<last n ∧ i=1) ∨ (phase n k=last n ∧ i=2)

def tape (n k : Nat) (i : Slot) : Word :=
  if i=0 then [] else if i=1 then
    (if phase n k=0 then [false] else payload (last n-phase n k))
  else [true]

variable {n k : Nat} {keep : Bool}

theorem start (n : Nat) : phase n 0=0 := Nat.zero_mod _
theorem bound (n k : Nat) : phase n k≤last n :=
  Nat.le_of_lt_succ (Nat.mod_lt _ (by unfold span;omega))

theorem forward (a : phase n k<last n) : phase n (k+1)=phase n k+1 := by
  change (k+1)%span n=_
  rw [←Nat.mod_add_mod k (span n) 1]
  exact Nat.mod_eq_of_lt (show phase n k+1<span n by unfold span;omega)

theorem wrap (a : phase n k=last n) : phase n (k+1)=0 := by
  have e := (Nat.mod_add_mod k (span n) 1).symm
  change phase n (k+1)=(phase n k+1)%span n at e
  rw [a,show last n+1=span n by rfl,Nat.mod_self] at e
  exact e

theorem parity (n k : Nat) : phase n k%2=k%2 := by
  exact Nat.mod_mod_of_dvd _ (show 2∣span n from ⟨n+2,by unfold span last zeros;omega⟩)

theorem table (n k : Nat) (c : Bool) :
    Fifo.table (program n c) k=
      if phase n k%2=0 then payload (zeros n) else if c then [true] else [] := by
  rw [parity]
  rfl

theorem repeats (n : Nat) (c : Bool) : Repeats (control n c) 0 (span n) := by
  refine ⟨by unfold span;omega,fun k _ => ?_⟩
  funext i
  simp only [control,phase,Nat.add_mod_right]

end Rule30.HiddenTile.Ivy.Gap
