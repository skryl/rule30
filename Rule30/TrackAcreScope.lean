import Rule30.TrackAcreJoint

/-! A common readout for both stages, with a fixed-site alarm on
the supported family. The final control example rules out using
the same alarm as a halting criterion for arbitrary useful words. -/
namespace Rule30.TrackAcre
open Stage
open Watched.Control.Seven.Edge.Sound
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
set_option Elab.async false

/-- The command and indices 0, 1 and 4 of the retained X bank.
Index 4 is padding on an unedited run. -/
def readout (x : Row) (s : Stage) (m i : Nat) :=
  let t := waitFor s i
  let z := port (count m) i
  (run x t z,run x (t+3) (z+2),run x (t+3) z,run x (t+3) (z+1))

theorem survives (x : Row) (s : Stage) (m : Nat) (f g : Nat → Trio)
    (e : ∀i,i<m → readout (edit x s m f) s m i=readout (edit x s m g) s m i) :
    ∀i,i<m → f i=g i := by
  apply independent
  intro i h
  have q := e i h
  simp only [readout,Prod.mk.injEq] at q
  simp only [receive,Prod.mk.injEq]
  refine ⟨q.1,q.2.1,?_⟩
  have a := low s i
  by_cases r : bottom s i=0
  · rw [r,Int.natCast_zero,Int.add_zero]
    exact q.2.2.1
  rw [show bottom s i=1 by omega,Int.natCast_one]
  exact q.2.2.2

theorem counterexample :
    let w := [true,false]
    Halts CTS.next CTS.halted (TrackRibbon.source (TrackRibbon.input (basis w) false)) ∧
    ¬alarmBit.eventually (code.row w) := by
  refine ⟨?_,((answer [true,false]).2 rfl).2.1⟩
  change Weave.Stops (Track.machine TrackRibbon.program).compile
    (false,TrackRibbon.input (basis [true,false]) false)
  rw [Track.shifted _ _ 2,TrackRibbon.substitute,Weave.Machine.terminal]
  exact ⟨3,rfl⟩

theorem matched :
    let w := [true,true]
    let z := [false,true]
    date w.length=1918056 ∧
    (∀t<1918056,¬alarmBit.fires (run (code.row w) t)) ∧
    alarmBit.fires (run (code.row w) 1918056) ∧
    ¬alarmBit.eventually (code.row z) ∧
    Halts CTS.next CTS.halted (TrackRibbon.source (TrackRibbon.input (basis w) false)) ∧
    ¬Halts CTS.next CTS.halted (TrackRibbon.source (TrackRibbon.input (basis z) false)) := by
  have a : TrackRibbon.Drain (TrackRibbon.burst (basis [true,true])) := ⟨1,rfl⟩
  have b : TrackRibbon.Cycle (TrackRibbon.burst (basis [false,true])) := TrackRibbon.gap_loop [] []
  have f := fires _ a
  have e : date [true,true].length=1918056 := by decide +kernel
  rw [e] at f
  exact ⟨e,f.1,f.2,silent _ b,(TrackRibbon.criterion _ _ (Or.inl a)).mpr (TrackRibbon.drains a).2,
    fun h => by
      have c := (TrackRibbon.criterion _ _ (Or.inr b)).mp h
      rw [(TrackRibbon.loops b).2] at c
      contradiction⟩

end Rule30.TrackAcre
