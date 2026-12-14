import Rule30.Register

/-!
The worked example in the public simulator. We read a physical cell after
each instruction on a single orbit. Byte assembly is an observer operation.
-/

namespace Rule30.Register.Serial
open Carrier

abbrev Program := List (Fin 16)

def ticks (gs : Program) (i : Nat) := (sequence (gs.take i)).length

def seed (gs : Program) (a b : Bool) :=
  (encoder (fun _ => sequence gs)).row [a,b]

def read (gs : Program) (a b : Bool) (i : Nat) :=
  run (seed gs a b) (ticks gs i) (8 - (ticks gs i : Int))

/-- Prefix length i is measured in instructions. The physical site moves
one cell to the left per tick, including during the instruction itself. -/
theorem read_eq (gs : Program) (a b : Bool) (i : Nat) :
    read gs a b i = (effect (gs.take i) a b).2 := by
  have h := computer (gs.take i) (gs.drop i) a b
  rw [List.take_append_drop] at h
  exact h.data.result

def transcript (gs : Program) (a b : Bool) :=
  (List.range gs.length).map fun i => read gs a b (i+1)

theorem transcript_eq (gs : Program) (a b : Bool) :
    transcript gs a b = (List.range gs.length).map fun i =>
      (effect (gs.take (i+1)) a b).2 := by
  simp only [transcript, read_eq]

def print : Program :=
  [ 6,9,6,9,3,12,10,0,
    2,1,8,5,11,7,2,13,
    8,15,2,14,1,4,11,8,
    6,7,2,8,4,7,11,1,
    8,6,10,2,12,6,12,8,
    6,12,10,13,11,8,5,14,
    2,6,7,4,11,6,12,8 ]

def byte (c : Char) : List Bool :=
  (List.range 8).map fun i => c.toNat.testBit (7-i)

theorem schedule : print.length = 56 ∧
    [8,16,24,32,40,48,56].map (ticks print) = [27,82,137,188,226,273,316] ∧
    effect print true true = (false,false) := by decide +kernel

theorem all_gates (g : Fin 16) : g ∈ print := by decide +revert +kernel

/-- The 56 observed bits are the seven ASCII characters, high bit first. -/
theorem message : transcript print true true = "RULE 30".toList.flatMap byte := by
  rw [transcript_eq]
  decide +kernel

end Rule30.Register.Serial
