import Rule30.CyclicScanHubChain
import Rule30.CyclicScanVoteRoute

/-! Connect a finite Relay series to the stationary Meter. The exact
first alarm holds without a startup exception, including every tick of
all gates, scans and the earlier preparation interval. -/
namespace Rule30.CyclicScan.Hub
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
set_option Elab.async false

def east (n : Nat) (u : List Step) := Choice.portAt n+4+16*↑u.length
def ground (n : Nat) (b : Bool) (u : List Step) :=
  plate (east n u) u (Choice.target n b)

theorem contact (n : Nat) (u : List Step) : seat (east n u) u-4=Choice.portAt n := by
  unfold seat east;omega

theorem reserve (n : Nat) (b : Bool) :
    Choice.target n b (Choice.portAt n-1)=false := by
  rw [Choice.target,show Choice.portAt n-1=Choice.station n+1+↑(29:Nat) by
    unfold Choice.portAt CyclicScan.Canal.contact Choice.station;omega,
    Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.upper]
  cases b <;> decide

variable {n s : Nat} {b d : Bool} {x : Row} {u : List Step}

theorem Entry.arrive (h : Entry (run x s) (east n u) (ground n b u) d) :
    Entry (run x (s+duration u)) (Choice.portAt n) (Choice.target n b) (!(fold u d)) := by
  rw [run_add]
  have w := h.finish (by rw [contact,reserve])
  rw [contact] at w
  exact w

theorem Entry.bridge (h : Entry (run x s) (east n u) (ground n b u) d)
    (f : CyclicScan.Canal.Room (s+duration u) n) (l : 2≤n) :
    Choice.Bridge (run x) (s+duration u) n b := by
  have g := Vote.Ready.face h.arrive
  exact ⟨f,l,fun _ a => f.protected g.1 (by omega),g,fun _ => run_add _ _ _⟩

theorem Entry.route (h : Entry (run x s) (east n u) (ground n b u) d)
    (f : CyclicScan.Canal.Room (s+duration u) n) (l : 2≤n) :
    let y := run x
    let t := s+duration u
    let fire := b=true ∨ fold u d=true
    ((∃ i, Meter.alarm y i) ↔ fire) ∧
    (∀ i, CyclicScan.Canal.first y i ↔ fire ∧ i=26*Choice.cycles t n b+73) ∧
    (fire → Meter.Trigger y (Choice.cycles t n b)) ∧ (¬fire → Meter.Active y) := by
  have g := h.bridge f l
  have a : Choice.call (run x) (s+duration u) n ↔ b=true ∨ fold u d=true := by
    rw [Choice.call,Choice.offset,g.face.real,h.arrive.2.2]
    simp
  exact ⟨g.detect.trans a,fun i => by rw [g.first,a],
    fun r => g.positive (a.mpr r),fun r => (g.negative (mt a.mp r)).active⟩

end Rule30.CyclicScan.Hub
