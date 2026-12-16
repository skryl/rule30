import Rule30.TrackSpanAction

namespace Rule30.TrackSignal.Span
open Rotor.Front.Pair.Compass hiding after bit
open Queue.Fast (Clock raw shape)
open Queue.Binary (age body)
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Ruler (frame)
set_option maxRecDepth 8192
set_option Elab.async false

/-! Iterating the reader starting on the given physical row.
Walk and Report have no input parameter or source-state argument. -/

open Queue.Flare.Focus.Path (live)

variable (P : Word)

def Walk (x : Row) : Nat → Row → Prop
  | 0,y => y=x
  | j+1,y => ∃z d,Walk x j z ∧ Action P z (some d) ∧ y=frame z (stride P*d)

def Report (x : Row) := ∃j y, Walk P x j y ∧ Action P y none

theorem orbit {x y : Row} {j : Nat} (h : Walk P x j y) :
    ∃t,y=frame x t := by
  induction j generalizing y with
  | zero => exact ⟨0,by rw [Walk] at h;rw [h,Ruler.origin]⟩
  | succ j ih =>
    rw [Walk] at h
    obtain ⟨z,d,a,_,rfl⟩ := h
    obtain ⟨t,rfl⟩ := ih a
    exact ⟨_,(Ruler.add ..).symm⟩

def picture (w : Word) (j : Nat) := (clock P).row (age j (atRank P w j).tape)

theorem step {w : Word} {j : Nat} {b : Bool} {v : Word}
    (l : live (table P) (Weave.input w) j) (g : (atRank P w j).tape=b::v) :
    frame (picture P w j) (stride P*Queue.Binary.cost (table P) j b v)=
      picture P w (j+1) := by
  have a : (atRank P w j).phase=Queue.phase (table P) (3*j) :=
    (Queue.Flare.Focus.Path.reaches l).1
  have h : atRank P w j=Queue.Flare.Focus.cfg (table P) (3*j) (b::v) := by
    rw [Queue.Flare.Focus.cfg,←a,←g]
  have q : atRank P w (j+1)=CTS.next (atRank P w j) :=
    Queue.Flare.Focus.Path.successor _ _ _
  rw [picture,picture,g,q,h,Queue.Flare.Focus.step]
  change frame ((clock P).row (age j (b::v))) ((clock P).P*_) =
    (clock P).row (age (j+1) (v++Queue.Binary.emit (table P) j b))
  rw [←Clock.add,(Queue.Binary.crossed ..).2]

end Rule30.TrackSignal.Span
