import Rule30.TrackChimeFrostFlightRibbonContact

/-! An external walk driven by one calibrated pair per command.
It stores the current dilation U and the logical launch n.
No separate spacing input or lookahead is permitted. -/
namespace Rule30.TrackChime.Frost.Flight.Ribbon
open HiddenTile.Ivy.Fifo (Word)
open Stencil (readPair pairAt instant receiver)
open HiddenTile.Ivy.Fifo (line cursor)
set_option Elab.async false
set_option maxHeartbeats 500000

open Point (direct slot)

inductive Walk (P : CTS.Program) (x : Row) (e : Int) (B : Nat) : Nat → Nat → Nat → Prop
  | initial {U} : Center.Edge x e → Wake x B → Spacing B U → Walk P x e B 0 0 U
  | step {i n U b} : Walk P x e B i n U → Call x e B i n b →
      Walk P x e B (i+1) (Point.direct i n b+Snap.pack (Point.slot P i b)*U)
        (U*8^(Point.slot P i b).length)

variable {P : CTS.Program} {w : Word} {e : Int} {B U i n : Nat}

theorem marker (z : Center.Edge (row w) e) : e=edge w := by
  by_cases l : e<edge w
  · have h := clear w e (.inl l); rw [z.1] at h; contradiction
  by_cases h : edge w<e
  · have := z.2 _ h;rw [first] at this;contradiction
  omega

theorem start (s : Walk P (row w) e B i n U) : e=edge w ∧ B=age w := by
  induction s with
  | initial z y _ => exact ⟨marker z,(awake ..).mp y⟩
  | step _ _ ih => exact ih

theorem point (s : Walk P (row w) (edge w) (age w) i n U) :
    Point.Visit P (seed w) (some (8^w.length)) i n (some U) := by
  induction s with
  | initial _ y g =>
    rw [((boot ..).mp ⟨y,g⟩).2]
    exact .initial
  | step _ a ih => exact .step ih ((call ..).mp a) .known

theorem ribbon {q : Point.Memo}
    (s : Point.Visit P (seed w) (some (8^w.length)) i n q) :
    ∃V,q=some V ∧ Walk P (row w) (edge w) (age w) i n V := by
  induction s with
  | initial =>
    have h := (boot w _ _).mpr ⟨rfl,rfl⟩
    exact ⟨_,rfl,.initial (bounded w).1 h.1 h.2⟩
  | @step i n q b z r v l a ih =>
    obtain ⟨V,rfl,d⟩ := ih
    have h := (call w i n b).mpr l
    have aux {a : Word} (m : Point.Move (seed w) i n b (some V) a z r) :
        z=Point.direct i n b+Snap.pack a*V ∧ r=some (V*8^a.length) := by
      cases m;exact ⟨rfl,rfl⟩
    obtain ⟨rfl,rfl⟩ := aux a
    exact ⟨_,rfl,.step d h⟩

end Rule30.TrackChime.Frost.Flight.Ribbon
