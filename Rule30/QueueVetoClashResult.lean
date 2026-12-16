import Rule30.QueueVetoClashEnd

/-! A fixed-station detector for a restricted Bobbin exhaustion
language. All diagnostic changes below are separate from the
ordinary row whose alarm equivalence is proved. -/
namespace Rule30.QueueVeto.Clash
open Compare (Pairs same Board)
open HiddenTile.Ivy.Fifo (Word)
open ForwardLoom.Bobbin (X Y)
open ForwardLoom.Bobbin.Fifo (State Digit Tape scan children send phase sweep printed load turn turns)
open ForwardLoom.Bobbin.Fifo.Clash (nums chunk tags)
open Rotor.Front.Pair.Compass.Queue.Binary (age body)
open Bobbin (program)
set_option maxRecDepth 8192
open Rotor.Front.Pair.Compass hiding after bit
open Queue.Tower.Sentry.Canal.Repetition (Failed)

variable (ps : Pairs) (k : Nat)

theorem detector : Watched.alarm.eventually (row ps k) ↔ Stops ps := by
  rw [encoded,Board.decision,halts];rfl

theorem heartbeat : Failed (run (row ps k)) 0 ↔ Stops ps := by
  rw [encoded,Board.heartbeat,halts];rfl

theorem report (h : Stops ps) : Watched.Control.First (row ps k) (board ps k).due := by
  rw [encoded]
  exact (board ps k).report ((halts ps).mp h)

theorem quietForever (h : ¬Stops ps) (t : Nat) : ¬Watched.alarm.fires (run (row ps k) t) := by
  rw [encoded]
  apply (board ps k).never
  change same ps=false
  cases r : same ps
  · rfl
  exact False.elim (h ((halts ps).mpr r))

theorem path :
    let b := board ps k
    let w := input ps
    let j := index ps.length
    Board.commandAt w j=date ps ∧ date ps<b.opening ∧
    b.opening<b.visit ∧ b.visit<b.trigger ∧
    (b.clock w).tap (j+1)=b.pin ∧
    run (row ps k) (date ps) (b.point (date ps) b.pin)=(!same ps) ∧
    run (row ps k) b.visit (b.point b.visit b.pin)=(!same ps) := by
  have g := matchesAt ps k
  dsimp only
  rw [encoded,←genuine ps k]
  exact ⟨g.interval.1,g.interval.2.1,g.interval.2.2.1,g.interval.2.2.2,
    g.decisionCell.1,g.chain.1,g.chain.2.1⟩

theorem diagnostic :
    let b := board ps k
    let w := input ps
    let edit := b.before w
    edit b.visit (b.point b.visit b.pin)=same ps ∧
    (∀m j v,¬Queue.Binary.parse (b.clock w) m (b.view edit (date ps)) j (same ps::v)=true) ∧
    (∀t,¬Watched.alarm.fires (b.veto t)) := by
  have g := matchesAt ps k
  dsimp only
  rw [←genuine ps k]
  have r := g.chain.2.2
  rw [Board.bad,Bool.not_not] at r
  exact ⟨r,g.erased,(board ps k).suppressed⟩

theorem comparison {u v : Word} (l : u.length=v.length) :
    let pairs := u.zip v
    (Watched.alarm.eventually (row pairs k) ↔ Stops pairs) ∧
    (Failed (run (row pairs k)) 0 ↔ Stops pairs) ∧
    (Stops pairs ↔ u=v) ∧
    (Stops pairs ↔ ∃z, (current pairs (index pairs.length)).tape=true::z ∧
      (current pairs (index pairs.length+1)).tape=z++[false]) :=
  ⟨detector _ _,heartbeat _ _,equal l,written _⟩

end Rule30.QueueVeto.Clash
