import Rule30.CompassGrowthCounterRaceGridHistory

/-!
Real debits and credits through a pass, followed by a return
to site −1 on remainder zero. This same return transfers the
whole initial X together with the first quotient.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Grid
open Rebound (digit)

variable {b : Board} {x y u m k i : Nat}

theorem Pass.scans (v : Pass b x y u m k) (p : 0<i) (l : i≤m) :
    Seen b x y (check b u m i) (debit u m i) (spot u i) := by
  induction i with
  | zero => omega
  | succ i ih =>
    by_cases e : i=0
    · subst i
      exact v.started
    have s := ih (by omega) (by omega)
    have h := v.ready.room
    rw [checkNext]
    by_cases d : digit i=2
    · have g := s.step (fun a => by cases a) (give u l d) (grant h l d)
      rw [show check b u m i+286=check b u m i+1+285 by omega]
      exact g.step (fun a => by cases a) (earned u m d) (granted h l d)
    exact s.step (fun a => by cases a) (skip u l d) (through h l d)

theorem Pass.credits (v : Pass b x y u m k) (d : digit i=2) (l : i<m) :
    Seen b x y (check b u m i+1) (credit u m i) (spot u i+1) := by
  have g : i%3=2 := congrArg Fin.val d
  exact (v.scans (by omega) (Nat.le_of_lt l)).step (fun a => by cases a)
    (give u l d) (grant v.ready.room l d)

theorem Pass.last (v : Pass b x y u m k) :
    Seen b x y (check b u m m) (debit u m m) (spot u m) :=
  v.scans v.ready.room.active (Nat.le_refl _)

theorem Pass.turn (v : Pass b x y u m (k+1)) : Turn b u m k := by
  cases v.ready with
  | pass h e g => exact ⟨h,e,g⟩

theorem Pass.returns (v : Pass b x y u m (k+1)) (l : i≤quote u m) :
    Seen b x y (west b u m i) (back u m i) (reach u m i) := by
  induction i with
  | zero =>
    rw [westFirst]
    exact v.last.step (fun a => by cases a) (Grid.turn _ v.turn.zero)
      (away v.turn.room v.turn.zero)
  | succ i ih =>
    rw [westNext]
    have g := (ih (by omega)).step (fun a => by cases a) (paid l) (toward _ l)
    exact g.step (fun a => by cases a) (filled ..) (pay ..)

theorem Pass.payments (v : Pass b x y u m (k+1)) (l : i<quote u m) :
    Seen b x y (west b u m i+1) (refill u m i) (reach u m i-1) :=
  (v.returns (Nat.le_of_lt l)).step (fun a => by cases a) (paid l) (toward _ l)

theorem Pass.handoff (v : Pass b x y u m (k+1)) :
    Seen b x y (b.date 0 (quote u m)+25) (beginY (quote u m)) 0 := by
  rw [←v.turn.next]
  exact (v.returns (Nat.le_refl _)).step (fun a => by cases a) (again ..) (arrive ..)

theorem Pass.next (v : Pass b x y u m (k+1)) : Pass b x y 0 (quote u m) k :=
  passOf v.turn.later v.handoff

theorem Pass.repeat (v : Pass b x y 0 m k) (l : i≤k) :
    Pass b x y 0 (m/3^i) (k-i) := by
  induction i with
  | zero => simpa using v
  | succ i ih =>
    have g := ih (by omega)
    rw [show k-i=k-(i+1)+1 by omega] at g
    simpa only [quote,Nat.zero_add,Nat.div_div_eq_div_mul,←Nat.pow_succ] using g.next

theorem Fit.rounds {n f s : Nat} (a : Fit b n f s x y) (l : i≤count f s) :
    Pass b x y 0 (merged n f s/3^i) (count f s-i) := by
  have v := a.first.next
  rw [a.total] at v
  exact v.repeat l

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Grid
