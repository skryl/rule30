import Rule30.CompassGrowthCounterRaceSoloTimer

/-!
The single moving read head reproduces the earlier station
on every tick. In particular it certifies both the positive
and negative outcomes of the source table.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division.Store.Sum.Solo
open Stop (detector)
variable {p : Nat}

def signal (w : Watch p) := w.wait.val=0 ∧ w.pc=.stop
def detects (w : Watch p) (z : Row) := ∃ t,signal (travel w z t)
def parked (w : Watch p) := w.wait.val=0 ∧ (w.pc=.stop ∨ w.pc=.bonus)
def Park (w : Watch p) (z : Row) (t : Nat) :=
  parked (travel w z t) ∧ ∀ i<t,¬parked (travel w z i)

theorem observes (p x y t : Nat) :
    let z := (code p plan).row (Growth.input x y)
    signal (travel (initial p) z t) ↔ Chase.signal (Chase.travel (Chase.initial p) z t) := by
  dsimp only
  rw [encoded _ _ _ _ (planned p y),signal,Chase.signal,(equal p x y t).1,(equal p x y t).2.2]

theorem parks (p x y t : Nat) :
    let z := (code p plan).row (Growth.input x y)
    parked (travel (initial p) z t) ↔ Chase.parked (Chase.travel (Chase.initial p) z t) := by
  dsimp only
  rw [encoded _ _ _ _ (planned p y),parked,Chase.parked,(equal p x y t).1,(equal p x y t).2.2]

theorem correct (p x y : Nat) :
    detects (initial p) ((code p plan).row (Growth.input x y)) ↔
      detector.eventually ((code p plan).row (Growth.input x y)) := by
  rw [←Chase.correct]
  exact exists_congr (observes p x y)

theorem realizes (p x y : Nat) :
    Halts (Two.step (program p)) (Two.stopped (program p)) (test p 0 x y) ↔
      detects (initial p) ((code p plan).row (Growth.input x y)) :=
  (Sum.realizes p x y).trans (correct p x y).symm

theorem finite (p x y : Nat) :
    let z := (code p plan).row (Growth.input x y)
    ∃ t≤Chase.deadline x y,Park (initial p) z t ∧
      (Halts (Two.step (program p)) (Two.stopped (program p)) (test p 0 x y) ↔
      (travel (initial p) z t).pc=.stop) := by
  obtain ⟨t,l,⟨h,g⟩,u⟩ := Chase.finite p x y
  refine ⟨t,l,⟨(parks p x y t).mpr h,fun i q f => g i q ((parks p x y i).mp f)⟩,?_⟩
  rw [encoded _ _ _ _ (planned p y)] at u ⊢
  rw [(equal p x y t).1];exact u

theorem agreement (p x y k : Nat) :
    let z := (code p plan).row (Growth.input x y)
    signal (travel (initial p) z k) ∨ detector.fires (run z k) →
    ∃ t n,signal (travel (initial p) z t) ∧ (∀ i<t,¬signal (travel (initial p) z i)) ∧
      Chase.Offset n ∧ Chase.First z (t+n) := by
  dsimp only
  have f := observes p x y
  dsimp only at f
  rw [f k]
  rw [encoded _ _ _ _ (planned p y)] at f ⊢
  intro h
  obtain ⟨t,n,⟨a,b⟩,g,l⟩ := Chase.agreement p x y (k:=k) h
  exact ⟨t,n,(f t).mpr a,fun i q u => b i q ((f i).mp u),g,l⟩

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division.Store.Sum.Solo
