import Rule30.TwoReachRaceStation

/-!
Stationary programs for the two independent tables. Supply a complete
cutoff for each shape, or use the length-only bound for at most four
labels on each side. Each conclusion quantifies over every raw tick.
-/
namespace Rule30.Two.Reach.Race
open Feedback.Five (State detector)
variable {d e : Shape} (x : Job d) (y : Job e)

def Wins := ∃ i, x.FirstAt i ∧ ∀ j, j<i → ¬y.FirstAt j
def EqualTime := ∃ i, x.FirstAt i ∧ y.FirstAt i

theorem ended {k : Nat} (a : d.Total k) :
    x.done k=true ↔ x.Halts := by
  constructor
  · intro u
    exact x.terminal.mpr ⟨k,u⟩
  intro h
  obtain ⟨i,g⟩ := x.terminal.mp h
  obtain ⟨j,_,v⟩ := (x.observed i).mp g
  exact (x.observed k).mpr ⟨j,Nat.le_of_lt (a _ _ rfl ⟨x.hx,x.hy⟩ j v),v⟩

theorem end_win {k : Nat} (a : d.Total k) : win x y k=true ↔ Wins x y := by
  rw [win_iff]
  constructor
  · rintro ⟨i,_,v⟩
    exact ⟨_,v⟩
  rintro ⟨i,v,u⟩
  exact ⟨i,Nat.le_of_lt (a _ _ rfl ⟨x.hx,x.hy⟩ i v),v,u⟩

theorem end_tie {k : Nat} (a : d.Total k) : tied x y k=true ↔ EqualTime x y := by
  rw [tie_iff]
  constructor
  · rintro ⟨i,_,v⟩
    exact ⟨_,v⟩
  rintro ⟨i,v,u⟩
  exact ⟨i,Nat.le_of_lt (a _ _ rfl ⟨x.hx,x.hy⟩ i v),v,u⟩

namespace Station

def stop (s : State) := decide (s=0)

theorem compare (h t : Nat) :
    detector.fires (run ((install x y order h 0 first).row []) t) ↔
      t=date d e order h ∧ Leads x y h := by
  rw [pulse,← status,(flags x y h).2.2,win_iff]

theorem meet (h t : Nat) :
    detector.fires (run ((install x y order h 0 both).row []) t) ↔
      t=date d e order h ∧ (∃ i, i≤h ∧ x.FirstAt i) ∧ (∃ j, j≤h ∧ y.FirstAt j) := by
  rw [pulse,← status,joint,Bool.and_eq_true,x.observed,y.observed]

theorem match_time (h t : Nat) :
    detector.fires (run ((install x y equality h 4 stop).row []) t) ↔
      t=date d e equality h ∧ Coincide x y h := by
  rw [pulse,same_time,← tie_iff]
  cases tied x y h
  · exact and_congr Iff.rfl (by decide)
  exact and_congr Iff.rfl (by decide)

theorem wins {k : Nat} (a : d.Total k) (t : Nat) :
    detector.fires (run ((install x y order k 0 first).row []) t) ↔
      t=date d e order k ∧ Wins x y := by
  rw [compare,← win_iff,end_win x y a]

theorem tie {k : Nat} (a : d.Total k) (t : Nat) :
    detector.fires (run ((install x y equality k 4 stop).row []) t) ↔
      t=date d e equality k ∧ EqualTime x y := by
  rw [match_time,← tie_iff,end_tie x y a]

theorem joint_halt {k : Nat} (a : d.Total k) (b : e.Total k) (t : Nat) :
    detector.fires (run ((install x y order k 0 both).row []) t) ↔
      t=date d e order k ∧ x.Halts ∧ y.Halts := by
  rw [meet,← x.observed,← y.observed,ended x a,ended y b]

/-- Only the first program needs a complete horizon for comparison
and coincidence. The other program may have any number of labels. -/
theorem one_small (a : d.m+1≤4) (t : Nat) :
    (detector.fires (run ((install x y order d.stop 0 first).row []) t) ↔
      t=date d e order d.stop ∧ Wins x y) ∧
    (detector.fires (run ((install x y equality d.stop 4 stop).row []) t) ↔
      t=date d e equality d.stop ∧ EqualTime x y) :=
  ⟨wins x y (Shape.small a) t,tie x y (Shape.small a) t⟩

theorem two_small (a : d.m+1≤4) (b : e.m+1≤4) (t : Nat) :
    detector.fires (run ((install x y order (last d e) 0 both).row []) t) ↔
      t=date d e order (last d e) ∧ x.Halts ∧ y.Halts :=
  joint_halt x y (available a b).1 (available a b).2 t

end Station
end Rule30.Two.Reach.Race
