import Rule30.TrackSignalTaps
import Rule30.CompassQueueBinaryPath

namespace Rule30.TrackSignal
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Weave (Machine Stops)
open Track (machine thin)
set_option maxRecDepth 8192
set_option Elab.async false

/-! Authenticity from the existing moving transition relation.
A Route is external verification. It still reads enough of the
moving row to certify each move. -/
open Rotor.Front.Pair.Compass hiding after bit
open Queue.Fast (Clock shape)
open Queue.Binary (age elapsed Move Loaded)
open Queue.Flare.Focus.Path (live state)

def Route (P : Word) (c : Clock) : Nat → Nat → Prop
  | 0,t => t=0
  | j+1,t => ∃ u d, Route P c j u ∧ Move c (shape (table P)) (c.row u) d ∧ t=u+d

variable {c : Clock} {w P : Word}

theorem route (g : Loaded c (table P)) (e : c.E=age 0 (Weave.input w)) (j t : Nat) :
    Route P c j t ↔ live (table P) (Weave.input w) j ∧
      t=elapsed (table P) (Weave.input w) j := by
  induction j generalizing t with
  | zero =>
    rw [Route,elapsed,show (state (table P) (Weave.input w) 0).tape=Weave.input w from rfl,
      Nat.sub_self]
    exact ⟨fun h => ⟨fun _ l => (Nat.not_lt_zero _ l).elim,h⟩,And.right⟩
  | succ j ih =>
    rw [Route]
    constructor
    · rintro ⟨u,d,h,v,rfl⟩
      obtain ⟨a,rfl⟩ := (ih u).mp h
      have f : Queue.Binary.State c (atRank P w j) (elapsed (table P) (Weave.input w) j) :=
        ⟨j,Queue.Binary.reaches e a⟩
      have l : live (table P) (Weave.input w) (j+1) := by
        intro i b
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ b) with rfl|p
        · exact (Queue.Binary.transition c g f).1.mp ⟨d,v⟩
        exact a i p
      obtain ⟨_,_,r,_,z,b,_⟩ := Queue.Binary.move g e l
      rw [(z _).mp v]
      exact ⟨l,b⟩
    rintro ⟨l,rfl⟩
    obtain ⟨_,_,r,_,z,b,_⟩ := Queue.Binary.move g e l
    exact ⟨_,r,(ih _).mpr ⟨fun i a => l i (by omega),rfl⟩,(z r).mpr rfl,b.symm⟩

theorem first {w P : Word} :
    Weave.Stops (machine P).compile (false,w) ↔
      ∃j, live (table P) (Weave.input w) j ∧ CTS.halted (atRank P w j) := by
  constructor
  · rintro ⟨j,h⟩
    change CTS.halted (atRank P w j) at h
    induction j using Nat.strongRecOn with
    | ind j ih =>
      by_cases a : live (table P) (Weave.input w) j
      · exact ⟨j,a,h⟩
      apply Classical.byContradiction
      intro z
      exact a fun i l b => z (ih i l b)
  rintro ⟨i,_,h⟩
  exact ⟨i,h⟩

end Rule30.TrackSignal
