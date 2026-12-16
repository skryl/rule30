import Rule30.PentaRailBoundary

namespace Rule30.Penta.Rail
open HiddenTile.Ivy.Fifo (Word)
open Rule30.Two.Feedback.Five (State Live Held packet act eval compose)
open Print (stepBy pulse move glyph mask ribbon)
open Watched.Control.Seven.Edge.Sound
set_option Elab.async false
set_option maxRecDepth 4096
variable {x y : Row} {u v w : Word} {s r a : Digit} {b : Bool} {P Q A B : Tape}

variable {L : List Slot}
open Rule30.Two.Feedback.Five (load)

/-- External installation. Retain the entire nonnegative half-row.
Replace the negative part with a prepared command tape. -/
def reload (P : Tape) (n : Nat) (x : Row) : Row := fun i =>
  if i<0 then load (weave P (collect P x n)) (fun _ => false) i else finish P n x i

theorem reloads (h : Live x (commands P L) y s) :
    Live (reload P L.length x) (commands P (descend P s L)) (fun _ => false)
      (finalPhase P s L) := by
  have e : Live x (commands P L ++ []) y s := by rwa [List.append_nil]
  constructor
  · intro i l
    rw [reload,if_pos l,wires e]
  intro i l
  rw [reload,if_neg (by omega)]
  exact (control e).data i l

def stages (P : Tape) (x : Row) (n : Nat) : Nat → Row × Nat
  | 0 => (x,n)
  | k+1 =>
    let prev := stages P x n k
    (reload P prev.2 prev.1,(P.length+3)*prev.2)

def clear (P : Tape) (c : Row × Nat) :=
  ∀ w ∈ collect P c.1 c.2, w=frame none

theorem frame_empty (z : Slot) : frame z=frame none ↔ z=none := by
  cases z <;> decide +revert +kernel



theorem clearFrames (L : List Slot) :
    (∀w∈L.map frame,w=frame none) ↔ remove L=[] := by
  induction L with
  | nil => simp [remove]
  | cons z L ih =>
    rw [List.map_cons,List.forall_mem_cons,ih,frame_empty]
    cases z
    · simp; rfl
    simp [remove]

def models (P : Tape) (c : Row × Nat) (σ : Penta.State) :=
  ∃ (Y : Row) (D : List Slot),c.2=D.length ∧ remove D=σ.ones ∧
    Live c.1 (commands P D) Y σ.write

theorem advance {c : Row × Nat} {σ : Penta.State} (h : models P c σ) :
    models P (reload P c.2 c.1,(P.length+3)*c.2) (turn P σ) ∧
    (clear P c ↔ (turn P σ).ones=[]) := by
  obtain ⟨Y,D,l,g,a⟩ := h
  have e : Live c.1 (commands P D ++ []) Y σ.write := by rwa [List.append_nil]
  rw [l]
  constructor
  · refine ⟨(fun _ => false),descend P σ.write D,(extent ..).symm,?_,?_⟩
    · rw [erased,g];rfl
    have t := reloads a
    rw [finalPhase,g] at t
    exact t
  rw [clear,l,measured e,clearFrames,erased,g];rfl


end Rule30.Penta.Rail
