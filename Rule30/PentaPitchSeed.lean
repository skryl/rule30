import Rule30.PentaPitchSend

namespace Rule30.Penta.Pitch
open Rule30.Two.Feedback
open Five (Device Live Held eval act compose)
open Tern (phase Bits)
set_option Elab.async false
set_option maxRecDepth 4096
variable {x y z : Row} {q b r t : Bool} {s : Digit} {i k R : Nat}
open Triad (Token)
open Counter (Program)
variable {Q : Type} {p : Program Q}
variable {α : Type} {u : Option α} {a : α} {L : List (Option α)}

def start (c : Code Q) (s : Two.Config Q) : Tape Q :=
  canvas c.size c.pos ((Triad.beginAt s).map some)

theorem lengthStart (c : Code Q) (s : Two.Config Q) :
    (start c s).length=c.size*(Triad.beginAt s).length := by
  rw [start,canvasLength c.bound,List.length_map]

theorem nonempty (c : Code Q) (s : Two.Config Q) : 0<(start c s).length := by
  rw [lengthStart,Triad.beginAt,Triad.encoded,List.length_map]
  exact Nat.mul_pos (Nat.zero_lt_of_lt c.large) (List.length_pos_iff.mpr (Counter.input_ne s))

theorem first (c : Code Q) (s : Two.Config Q) : strip (start c s)=Triad.beginAt s := by
  rw [start,erased,stripMap]

def letter (c : Code Q) (d : Token Q) (j : Nat) := (c.index (j%c.size)).getD d

theorem startRead (c : Code Q) (s : Two.Config Q) (d a : Token Q) (j : Nat)
    (h : (start c s)[j]?=some (some a)) : letter c d j=a := by
  rw [start,hit c.bound] at h
  obtain ⟨i,_,rfl⟩ := h
  rw [letter,Nat.mul_add_mod,Nat.mod_eq_of_lt (c.bound _),c.recover]
  rfl

theorem phaseLetter (c : Code Q) (d : Token Q) (j : Nat) :
    letter c d (j+c.size)=letter c d j := by
  rw [letter,letter,Nat.add_mod_right]


end Rule30.Penta.Pitch
