import Rule30.PentaRailReload

namespace Rule30.Penta.Rail
open HiddenTile.Ivy.Fifo (Word)
open Rule30.Two.Feedback.Five (State Live Held packet act eval compose)
open Print (stepBy pulse move glyph mask ribbon)
open Watched.Control.Seven.Edge.Sound
set_option Elab.async false
set_option maxRecDepth 4096
variable {x y : Row} {u v w : Word} {s r a : Digit} {b : Bool} {P Q A B : Tape}

def initial (P A : Tape) :=
  let D := A.map some
  (start P D.length (seed P 0 D),D.length)

def study (P A : Tape) (k : Nat) :=
  let c := initial P A
  stages P c.1 c.2 k

theorem firstStage (h : Live x (commands P (A.map some)) y 0) :
    models P (x,(A.map some).length) ⟨0,A⟩ := by
  refine ⟨y,A.map some,rfl,?_,h⟩
  change remove (A.map some)=A
  clear h
  induction A with
  | nil => rfl
  | cons r A ih =>
    change r :: remove (A.map some)=r::A
    rw [ih]

theorem simulation (P A : Tape) (k : Nat) :
    models P (study P A k) (turns P ⟨0,A⟩ k) := by
  induction k with
  | zero =>
    dsimp only [study,initial,stages,turns]
    obtain ⟨y,h⟩ := launch P 0 (A.map some)
    exact firstStage h
  | succ k ih =>
    rw [study,stages,turns]
    exact (advance ih).1

theorem readings (P A : Tape) (k : Nat) :
    clear P (study P A k) ↔ (turns P ⟨0,A⟩ (k+1)).ones=[] :=
  (advance (simulation P A k)).2



theorem empties (P A : Tape) :
    (∃k,clear P (study P A k)) ↔ drains P ⟨0,A⟩ := by
  constructor
  · rintro ⟨k,h⟩
    exact ⟨k+1,(readings P A k).mp h⟩
  rintro ⟨_|k,h⟩
  · change A=[] at h
    subst A
    exact ⟨0,(readings P [] 0).mpr rfl⟩
  exact ⟨k,(readings P A k).mpr h⟩


end Rule30.Penta.Rail
