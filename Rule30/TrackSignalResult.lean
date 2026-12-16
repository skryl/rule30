import Rule30.TrackSignalRoute

namespace Rule30.TrackSignal
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Weave (Machine Stops)
open Track (machine thin)
set_option maxRecDepth 8192
set_option Elab.async false

/-! Every genuine launch has the same fourteen-tap test,
even after an arbitrary common wait. The moving addresses and
command synchronization have not been replaced by a local alarm. -/
open Rotor.Front.Pair.Compass hiding after bit
open Queue.Fast (Clock)
open Queue.Binary (age Loaded)
open Ruler (frame)

def compareAt (c : Clock) (j t s : Nat) :=
  agrees c j (frame (c.row t) s) (frame (c.row (reference c j)) s)

variable {c : Clock} {w P : Word} (p : P≠[])
    (g : Loaded c (table P)) (e : c.E=age 0 (Weave.input w))

include p g e

theorem launch {j t : Nat} (h : Route P c j t) (s : Nat) :
    compareAt c j t s=true ↔ CTS.halted (atRank P w j) := by
  obtain ⟨a,rfl⟩ := (route g e _ _).mp h
  exact TrackSignal.exact (Queue.Binary.reaches e a).2.1 (legal p w j) s

theorem all (s : Nat) :
    Weave.Stops (machine P).compile (false,w) ↔
      ∃j t, Route P c j t ∧ compareAt c j t s=true := by
  rw [first]
  constructor
  · rintro ⟨j,h,v⟩
    have z := (route g e j _).mpr ⟨h,rfl⟩
    exact ⟨_,_,z,(launch p g e z s).mpr v⟩
  rintro ⟨j,t,h,v⟩
  exact ⟨j,((route g e j t).mp h).1,(launch p g e h s).mp v⟩

end Rule30.TrackSignal
