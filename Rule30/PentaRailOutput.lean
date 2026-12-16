import Rule30.PentaRailSlot

namespace Rule30.Penta.Rail
open HiddenTile.Ivy.Fifo (Word)
open Rule30.Two.Feedback.Five (State Live Held packet act eval compose)
open Print (stepBy pulse move glyph mask ribbon)
open Watched.Control.Seven.Edge.Sound
set_option Elab.async false
set_option maxRecDepth 4096
variable {x y : Row} {u v w : Word} {s r a : Digit} {b : Bool} {P Q A B : Tape}

def output (P : Tape) (x : Row) : List Frame :=
  let x1 := stepBy x 41
  let x2 := stepBy (stepBy x1 41) 8
  band x 8 :: band x1 8 :: band x2 8 :: capture (stepBy (stepBy x2 41) 8) P.length

theorem single {z : Slot} (h : Live x (script P z ++ v) y s) :
    output P x=(children P s z).map frame := by
  simp only [script,List.append_assoc] at h
  have h1 := Print.unlock h
  have h2 := Print.moveNext (Print.unlock h1)
  have h3 := Print.moveNext (Print.unlock h2)
  have zero (s : Digit) : s+0=s := by decide +revert
  dsimp only [output]
  rw [emitted h,emitted h1,emitted h2,captured h3,zero,zero]
  simp only [child_frame,children,List.map_cons,after]

def remove (L : List Slot) : Tape := L.filterMap id

theorem takePayload (P : Tape) (b : Bool) (s : Digit) :
    remove (payload P b s)=if b then P.map (s+·) else [] := by
  induction P with
  | nil => simp [payload,remove]
  | cons a P ih =>
    change remove (child b (s+a)::payload P b s)=_
    unfold remove at *
    rw [List.filterMap_cons,ih]
    cases b <;> rfl



theorem skip (P : Tape) (s : Digit) :
    remove (children P s none)=[] ∧ after s none=s := by
  have e : remove (children P s none)=remove (payload P false (after s none)) := rfl
  rw [e,takePayload]
  exact ⟨rfl,(show ∀q : Digit,after q none=q by decide) s⟩

theorem done (P : Tape) (s r : Digit) :
    remove (children P s (some r))=put P s r ∧ after s (some r)=next s r := by
  refine ⟨?_,by decide +revert +kernel⟩
  have c (z : Slot) (L : List Slot) :
      remove (z::L)=z.toList ++ remove L := by cases z <;> rfl
  rw [children,c,c,c,takePayload]
  have h : r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 := by decide +revert
  have zero : s+0=s := by decide +revert
  rcases h with rfl|rfl|rfl|rfl|rfl <;>
    simp [held,child,put,after,bumps,bump,raiseBy,zero]


end Rule30.Penta.Rail
