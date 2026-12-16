import Rule30.CyclicScanHubBoard

/-! Live generation into Relay, including any number of successive
generated Echo scans. Meter observes the full interval from tick zero. -/
namespace Rule30.CyclicScan.Hub
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
set_option Elab.async false

def count (r m : Nat) (v : Board) := Vote.links r (v.done (Gate.stage m))
def origin (r m : Nat) (v : Board) := v.origin (count r m v)
def extent (r m : Nat) (v : Board) := origin r m v+launch m+87
def seed (r : Nat) (v : Board) (b : Bool) (w : Input) :=
  CyclicScan.Canal.load w (origin r w.length v) (v.slots (count r w.length v) b)
def arrival (r m : Nat) (v : Board) (b : Bool) :=
  Choice.cycles (v.done (Gate.stage m)) (count r m v) b

theorem far (r m : Nat) (v : Board) : 2≤count r m v := by
  unfold count Vote.links CyclicScan.Canal.length;omega

variable (r : Nat) (v : Board) (b : Bool) (w : Input)

theorem handoff :
    let n := count r w.length v
    Entry (run (seed r v b w) (Gate.stage w.length)) (v.origin n)
      (v.slots n b) (Gate.survives w) :=
  CyclicScan.Canal.handoff _ _ _

theorem powered :
    let n := count r w.length v
    Entry (run (seed r v b w) (v.startAt (Gate.stage w.length))) (east n v.rounds)
      (ground n b v.rounds) (v.result (Gate.survives w)) :=
  (handoff r v b w).relay

theorem bridge :
    Choice.Bridge (run (seed r v b w)) (v.done (Gate.stage w.length)) (count r w.length v) b :=
  (powered r v b w).bridge (Vote.room _ _) (far _ _ _)

theorem output :
    let y := run (seed r v b w)
    let n := count r w.length v
    let t := v.done (Gate.stage w.length)
    y t (Choice.portAt n)=(!(fold v.rounds (v.result (Gate.survives w)))) ∧
      y t (Choice.offset n)=b :=
  ⟨(powered r v b w).arrive.2.2,(bridge r v b w).face.real⟩

theorem detector :
    let y := run (seed r v b w)
    let fire := v.fire b (Gate.survives w)
    ((∃ i, Meter.alarm y i) ↔ fire) ∧
    (∀ i, CyclicScan.Canal.first y i ↔ fire ∧ i=26*arrival r w.length v b+73) ∧
    (fire → Meter.Trigger y (arrival r w.length v b)) ∧ (¬fire → Meter.Active y) :=
  (powered r v b w).route (Vote.room _ _) (far _ _ _)

theorem safe :
    Echo.Protected (run (seed r v b w)) (origin r w.length v-149) w := by
  intro t j h
  have e := CyclicScan.Canal.above w (origin r w.length v)
    (v.slots (count r w.length v) b)
    t (j+(origin r w.length v-149)+2) (by omega)
  rw [show j+(origin r w.length v-149)+2+147-origin r w.length v=j by omega] at e
  exact e

theorem repeated (k : Nat) (p : List Bool) :
    let z := Echo.install (k*(encode p).length) (encode p)
    Echo.Sequence p (run (seed r v b z)) (origin r z.length v-149) k :=
  (safe _ _ _ _).ready.sequence

theorem start : Lower (seed r v b w) 41 11 :=
  (bridge r v b w).past 0 (by unfold Board.done Board.startAt Gate.stage;omega)

end Rule30.CyclicScan.Hub
