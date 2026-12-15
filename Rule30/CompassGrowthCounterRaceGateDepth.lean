import Rule30.CompassGrowthCounterRaceGateResult

/-!
The substituted trajectory takes d+1 additional return
legs. Their actual terminal dates are determined by the
new amount. The final stop precedes the stationary signal.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Gate
open Grid (firstX firstY merged)
open Rebound (digit)

def amount (d s : Nat) := small d / 3^s
def elapsed (d s : Nat) := 572*(small d-amount d s)

theorem preceding (k d s : Nat) (l : s≤k) :
    Grid.Pass (fromBoard k d) (firstX k) (firstY (n k d) (k+1))
      0 (merged (n k d) k (k+1) / 3^s) (k-s) := by
  have e : Grid.count k (k+1)=k := by simp [Grid.count,Nat.min_eq_left (Nat.le_succ _)]
  have g := (Grid.grid (n:=n k d) (i:=k) (j:=k+1)
    (by unfold n;omega) (by unfold n;omega)).rounds (i:=s) (by omega)
  rw [e] at g
  exact g

theorem later (d s : Nat) (l : s≤d+1) :
    Grid.Pass (toBoard d) (firstX d) (firstY d d) 0 (amount d s) (d+1-s) :=
  (target d).repeat l

theorem date (d s : Nat) :
    common d+elapsed d s=Grid.check (toBoard d) 0 (amount d s) (amount d s) := by
  have h : amount d s≤small d := Nat.div_le_self _ _
  have u := (target d).ready.room.bound
  unfold common elapsed Grid.check Grid.Board.date Rebound.scan
  omega

theorem returns (k d s : Nat) (l : s≤d) :
    digit (amount d s)=0 ∧
    changed k d (elapsed d s)=Grid.mark (.debit 0) (Grid.spot 0 (amount d s)) ∧
    changed k d (elapsed d s+17)=Grid.mark .back (Grid.reach 0 (amount d s) 0) := by
  have a := later d s (by omega)
  rw [show d+1-s=d-s+1 by omega] at a
  have v := a.last.station
  have g := (a.returns (Nat.zero_le _)).station
  rw [Grid.westFirst] at g
  simp only [Grid.debit,a.turn.zero] at v
  rw [future,future,watch,(acceptedRun d).1,(acceptedRun d).2.1,
    ←Nat.add_assoc,date]
  exact ⟨a.turn.zero,v,g⟩

theorem terminal (k d : Nat) :
    let m := amount d (d+1)
    let t := elapsed d (d+1)
    digit m=1 ∧
    changed k d t=Grid.mark (.debit 1) (Grid.spot 0 m) ∧
    changed k d (t+1)=Grid.mark .stop (Grid.spot 0 m) ∧
    turn k d+t+1<time k d := by
  have a := later d (d+1) (Nat.le_refl _)
  rw [Nat.sub_self] at a
  have v := a.last.station
  obtain ⟨e,w⟩ := a.accepted (good d)
  simp only [Grid.debit,e] at v
  dsimp only
  rw [future,future,watch,(acceptedRun d).1,(acceptedRun d).2.1,
    ←Nat.add_assoc,date]
  refine ⟨e,v,w.station,?_⟩
  unfold turn time due Grid.check elapsed Rebound.limit Rebound.scan
  omega

theorem unbounded (k d : Nat) :
    Switch k d ∧
    (∀s≤k,Grid.Pass (fromBoard k d) (firstX k) (firstY (n k d) (k+1))
      0 (merged (n k d) k (k+1)/3^s) (k-s)) ∧
    (∀s≤d,changed k d (elapsed d s+17)=Grid.mark .back (Grid.reach 0 (amount d s) 0)) ∧
    changed k d (elapsed d (d+1)+1)=Grid.mark .stop (Grid.spot 0 (amount d (d+1))) :=
  ⟨cross k d,preceding k d,fun s l => (returns k d s l).2.2,(terminal k d).2.2.1⟩

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Gate
