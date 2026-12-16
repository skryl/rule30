import Rule30.CyclicScanVoteInvert
import Rule30.CyclicScanChoiceFull

/-! Any fresh majority chain can terminate in a normal or
priority Coupler. The two possible release dates differ by exactly
one lap of the live stationary queue. The entire prefix is covered. -/
namespace Rule30.CyclicScan.Vote
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
set_option Elab.async false

def links (r t : Nat) := CyclicScan.Canal.length t (r+1)
def east (n : Nat) (cs : List Pins) := Choice.portAt n+15*↑cs.length
def plate (n : Nat) (b : Bool) (cs : List Pins) :=
  prepare (east n cs) cs (Choice.target n b)
def done (s : Nat) (cs : List Pins) := s+15*cs.length

theorem room (r t : Nat) : CyclicScan.Canal.Room t (links r t) := by
  constructor
  · intro k l;unfold links CyclicScan.Canal.length;omega
  unfold links CyclicScan.Canal.length;omega

theorem reserve (n : Nat) (b : Bool) :
    Choice.target n b (Choice.portAt n-2)=true := by
  rw [Choice.target,show Choice.portAt n-2=Choice.station n+1+↑(28:Nat) by
    unfold Choice.portAt CyclicScan.Canal.contact Choice.station;omega,
    Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.upper]
  cases b <;> decide

variable {x : Row} {e b : Bool} {s n : Nat} {cs : List Pins}

theorem Ready.face (h : Ready x (Choice.portAt n) (Choice.target n b) e) :
    Choice.Face x (Choice.station n) b := by
  constructor
  · intro i
    rw [h.1 _ (by unfold Choice.portAt CyclicScan.Canal.contact Choice.station;omega),Choice.target]
    exact lower _ _ _ i
  intro i l
  by_cases k : i=29
  · rw [k,show Choice.station n+1+↑(29:Nat)=Choice.portAt n-1 by
      unfold Choice.portAt CyclicScan.Canal.contact Choice.station;omega,h.2.1]
    cases b <;> decide
  rw [h.1 _ (by unfold Choice.portAt CyclicScan.Canal.contact Choice.station;omega),
    Choice.target,Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.upper]

theorem Ready.arrive (h : Ready (run x s) (east n cs) (plate n b cs) e) :
    Ready (run x (done s cs)) (Choice.portAt n) (Choice.target n b) (fold cs e) := by
  rw [done,run_add]
  unfold plate at h
  have v := h.through (by rw [east,Int.add_sub_cancel,reserve])
  rw [east,Int.add_sub_cancel] at v
  exact v

theorem Ready.bridge (h : Ready (run x s) (east n cs) (plate n b cs) e)
    (u : CyclicScan.Canal.Room (done s cs) n) (l : 2≤n) :
    Choice.Bridge (run x) (done s cs) n b := by
  have f := h.arrive.face
  exact ⟨u,l,fun _ g => u.protected f.1 (by omega),f,fun _ => run_add _ _ _⟩

theorem Ready.route (h : Ready (run x s) (east n cs) (plate n b cs) e)
    (u : CyclicScan.Canal.Room (done s cs) n) (l : 2≤n) :
    let y := run x
    let t := done s cs
    let fire := b=true ∨ fold cs e=false
    ((∃ i, Meter.alarm y i) ↔ fire) ∧
    (∀ i, CyclicScan.Canal.first y i ↔ fire ∧ i=26*Choice.cycles t n b+73) ∧
    (fire → Meter.Trigger y (Choice.cycles t n b)) ∧ (¬fire → Meter.Active y) := by
  have f := h.bridge u l
  have g : Choice.call (run x) (done s cs) n ↔ b=true ∨ fold cs e=false := by
    rw [Choice.call,Choice.offset,f.face.real,h.arrive.2.2]
  exact ⟨f.detect.trans g,fun i => by rw [f.first,g],
    fun q => f.positive (g.mpr q),fun q => (f.negative (mt g.mp q)).active⟩

end Rule30.CyclicScan.Vote
