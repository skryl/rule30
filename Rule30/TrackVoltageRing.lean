import Rule30.TrackVoltageUnique

namespace Rule30.TrackSignal.Beacon
open Rotor.Front.Pair.Compass hiding after bit
open Queue.Fast (Clock raw shape)
open Queue.Binary (age body)
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Ruler (frame)
set_option maxRecDepth 8192
set_option Elab.async false
open Track (machine Approaches boundary Ends)
open Track.Timing (ten warning)

/-! The same span indices and the same single head tap as the
moving reader. No comparison against the rest of the tape. -/

open Span (edge rank clock sample picture)
open Queue.Flare.Focus.Path (live)

variable (P : Word)

def Ring (x : Row) := ∃a, Center.Edge x (edge P a) ∧
  a.log2=rank a+11 ∧ sample P (rank a) x=true

theorem test (a : Nat) :
    Ring P ((clock P).row a) ↔
      a.log2=rank a+11 ∧ sample P (rank a) ((clock P).row a)=true := by
  constructor
  · rintro ⟨u,h,z⟩
    rwa [Span.exposed P h] at z
  exact fun e => ⟨a,Span.visible P a,e⟩

theorem cells (j : Nat) {v : Word} (l : Span.Closed v) :
    Ring P ((clock P).row (age j v)) ↔ v.length=10 ∧ v.head?=some true := by
  rw [test,Span.bottom,Span.query]
  cases v with
  | nil => simp [Span.bare]
  | cons b v =>
    rw [Span.top l,List.length_cons]
    simp only [List.headD_cons,List.head?_cons,Option.some.injEq]
    constructor <;> rintro ⟨a,h⟩ <;> exact ⟨by omega,h⟩

theorem physical (w : Word) (j : Nat) :
    Ring P (picture P w j) ↔ (atRank P w j).tape=ten := by
  rw [picture,cells P j (Span.closed P w j),unique]

def Observed (x : Row) (j : Nat) := ∃y, Span.Walk P x j y ∧ Ring P y

theorem observed (w : Word) (j : Nat) :
    Observed P ((Span.code P).row (Weave.input w)) j ↔
      live (table P) (Weave.input w) j ∧ (atRank P w j).tape=ten := by
  rw [Span.encoded]
  change Observed P (picture P w 0) j ↔ _
  constructor
  · rintro ⟨y,h,a⟩
    obtain ⟨l,rfl⟩ := (Span.path P w j y).mp h
    exact ⟨l,(physical P w j).mp a⟩
  rintro ⟨l,g⟩
  exact ⟨_,(Span.path P w j _).mpr ⟨l,rfl⟩,(physical P w j).mpr g⟩

end Rule30.TrackSignal.Beacon
