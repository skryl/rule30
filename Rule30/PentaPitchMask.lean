import Rule30.PentaPitchDetect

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
variable {c : Code Q} {d : Token Q} {s₀ : Two.Config Q} {w : Supply p c d} {f : Points}

def test (p : Program Q) (c : Code Q) (v : Token Q) (q : Bool) (k : Nat) :=
  (sheet p c q (some v))[k]?.join.isSome

theorem tests (p : Program Q) (c : Code Q) (v : Token Q) (q : Bool) (k : Nat) :
    test p c v q k=true ↔ scheduled p c v q k := by
  have h : test p c v q k=true ↔
      ∃a,(sheet p c q (some v))[k]?=some (some a) := by
    unfold test
    cases (sheet p c q (some v))[k]? with
    | none => simp
    | some u => cases u <;> simp
  rw [h]
  simp only [sheetAt,emit,scheduled]
  exact exists_comm

def mask (p : Program Q) (c : Code Q) (d : Token Q) (j h : Nat) :=
  test p c (letter c d j) false h || test p c (letter c d j) true h

theorem permitted (p : Program Q) (c : Code Q) (d : Token Q) (j h : Nat) :
    mask p c d j h=true ↔ enabled p c (letter c d j) h := by
  rw [mask,Bool.or_eq_true,tests,tests,enabled]

theorem maskCycle (p : Program Q) (c : Code Q) (d : Token Q) (j h : Nat) :
    mask p c d (j+c.size) h=mask p c d j h := by
  rw [mask,phaseLetter,mask]


end Rule30.Penta.Pitch
