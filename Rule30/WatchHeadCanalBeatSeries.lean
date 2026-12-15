import Rule30.WatchHeadCanalBeatRequests
import Rule30.CompassBellCrestGridSeriesRegular

/-!
Use the same source tapes as Grid.Series. The western deadline
depends only on the threshold and height. All mask positions
arrive from the east at one cell per ordinary tick.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Beat
open Watched.Control (Rail pairs shove push)
open Bell.Crest.Scan.Split.Grid.Series (Bank synchronized increasing separated)
open Compare.Series (second sites ready model)
open Compare (Clear)

def ask (i : Nat) := if i=0 then 51 else 15+129*i
def cutoff (i : Nat) := if i=0 then 21 else 129*i-15
def deadline (a : Bank) := cutoff (Compare.Series.first a)
def pins (a : Bank) := (sites a).map ask
def layout (a : Bank) := board (deadline a) (pins a)

variable {i j : Nat} {a : Bank}

theorem monotone (l : i≤j) : ask i≤ask j := by
  unfold ask;split <;> split <;> omega

theorem ordered : ask i<cutoff j ↔ i<j := by
  unfold ask cutoff;split <;> split <;> omega

theorem aligned (a : Bank) : deadline a%36=21 := by
  unfold deadline cutoff Compare.Series.first Bell.Crest.Scan.Split.Grid.Series.port
  split <;> omega

theorem least (a : Bank) :
    ask (second a)∈pins a ∧ ∀ i∈pins a,ask (second a)≤i := by
  obtain ⟨l,m⟩ := Compare.Series.active a
  refine ⟨List.mem_map.mpr ⟨_,l,rfl⟩,?_⟩
  intro i e
  obtain ⟨j,k,rfl⟩ := List.mem_map.mp e
  exact monotone (m _ k)


theorem selected (p : a.hit) : ask (second a)=a.testAt := by
  have h : 0<a.h := by
    have r := a.bound
    unfold Bell.Crest.Scan.Split.Grid.Series.top at r
    unfold Bank.hit at p
    by_cases z : 0<a.h
    · exact z
    rw [show a.h=0 by omega,Nat.pow_zero] at r;omega
  have l : 0<second a :=
    Nat.lt_of_le_of_lt (Nat.zero_le _) (Nat.lt_of_lt_of_le (separated h)
      (increasing a.h (Nat.zero_le a.index)))
  rw [ask,if_neg (by omega),Bank.testAt,synchronized];rfl

theorem yes (p : a.hit) : Watched.Control.First (layout a) a.testAt := by
  rw [←selected p]
  exact first (ordered.mpr ((Compare.Series.order a).mpr p)) (least a).1 (least a).2

theorem quiet (p : ¬a.hit) : ¬Watched.alarm.eventually (layout a) := by
  have k := Nat.le_of_not_gt (fun h => p ((Compare.Series.order a).mp (ordered.mp h)))
  exact muted (fun i r => Nat.le_trans k ((least a).2 i r))

theorem verdict (a : Bank) : Watched.alarm.eventually (layout a) ↔ a.hit := by
  exact ⟨fun e => Classical.byContradiction (fun p => quiet p e),fun p => ⟨_,(yes p).1⟩⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Beat
