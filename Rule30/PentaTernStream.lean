import Rule30.PentaTernPadding

namespace Rule30.Penta.Tern
open Rule30.Two.Feedback
open Rule30.Two.Feedback.Five (eval compose)
open Cord (Ready symbol record beam)
open Triad (Token)
open Counter (Program)
set_option Elab.async false
set_option maxRecDepth 4096
variable {α Q : Type} {s : Digit} {q b c : Bool} {x : Row}
variable [DecidableEq Q] {p : Program Q}
variable {S : List (Label Q)} {a : Slot Q} {L : Tape Q}

abbrev Points (Q : Type) := Nat → Row × Signals Q

def slide (f : Points Q) (j : Nat) : Nat → List (Signals Q)
  | 0 => []
  | n+1 => (f j).2 :: slide f (j+1) n

def out (p : Program Q) (S : List (Label Q)) (f : Points Q) (j : Nat) :=
  circuit p S (f j).1 (f j).2

def flag (p : Program Q) (S : List (Label Q)) (f : Points Q) (j : Nat) :=
  (out p S f j).flag

def start (s : Two.Config Q) : Tape Q := (Triad.beginAt s).map (fun a => some (false,a))

omit [DecidableEq Q] in
theorem nonempty (s : Two.Config Q) : 0<(start s).length := by
  rw [start,List.length_map,Triad.beginAt,Triad.encoded,List.length_map]
  exact List.length_pos_iff.mpr (Counter.input_ne s)

omit [DecidableEq Q] in
theorem first (s : Two.Config Q) : strip (start s)=Triad.beginAt s := by
  simp [strip,start,List.filterMap_map,Function.comp_def]

structure Wired (p : Program Q) (S : List (Label Q)) (s : Two.Config Q)
    (f : Points Q) : Prop where
  row : (f 0).1=Cord.seed [] []
  initial : slide f 0 (start s).length=(start s).map bit
  advance : ∀j,(f (j+1)).1=(out p S f j).field
  delay : ∀j,slide f ((start s).length+3*j) 3=(out p S f j).slots


end Rule30.Penta.Tern
