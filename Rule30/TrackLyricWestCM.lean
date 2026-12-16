import Rule30.TrackLyricWestLatch
import Rule30.DoubleRelayBobbinTrackLatchScript

/-! The same observation law for both fixed universal eight-phase
interpreters. The only remaining hypothesis at a reading is that it
happens at a genuine command opening. No ordinal need be supplied. -/
namespace Rule30.TrackLyric.West
open Rotor.Front.Pair.Compass
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track
set_option Elab.async false
set_option maxHeartbeats 650000
set_option maxRecDepth 1500

def authorized (x : Row) (t : Nat) :=
  ∃k,Contact.Open 8 (Queue.data Latch.Fixed.program).length x k t

def observes (x : Row) (t : Nat) := run x t (site Latch.Fixed.program t)=true

theorem cm2 (p : Two.CM.Table) (s : Two.CM.State) (cut : Nat) :
    (∃t,cut≤t ∧ authorized (Epoch.cm p s) t ∧ observes (Epoch.cm p s) t) ↔
      Two.CM.Terminates p s := by
  have e := Latch.Fixed.correct (Two.CM.program p) (Two.CM.start p s)
  have l := large Latch.Fixed.alphabet Latch.Fixed.controller
    (Latch.Fixed.cells (Two.CM.program p) (Two.CM.start p s))
  exact (detects e l cut).trans ((Two.CM.correct p s).trans (Two.CM.partialRun p s))

theorem exactBit (p : Two.CM.Table) (s : Two.CM.State) (k t : Nat)
    (o : Contact.Open 8 (Queue.data Latch.Fixed.program).length (Epoch.cm p s) k t) :
    observes (Epoch.cm p s) t ↔
      Contact.sensor (Queue.data Latch.Fixed.program).length (Epoch.cm p s) k t := by
  exact West.command (P:=Latch.Fixed.P)
    (large Latch.Fixed.alphabet Latch.Fixed.controller
      (Latch.Fixed.cells (Two.CM.program p) (Two.CM.start p s))) o

theorem script {n : Nat} (p : Fin n → Two.Instr (Fin n)) (s : Two.Config (Fin n)) (cut : Nat) :
    let X := Latch.Script.board p s
    let q := Latch.Script.program
    (∃t,cut≤t ∧ (∃k,Contact.Open 8 (Queue.data q).length X k t) ∧
      run X t (site q t)=true) ↔ Halts (Two.step p) (Two.stopped p) s :=
  detects (Latch.Script.correct p s)
    (large Latch.Script.alphabet Latch.Script.controller (Latch.Script.cells p s)) cut

end Rule30.TrackLyric.West
