import Rule30.CompassGrowthCounterRaceGridPass

/-!
The actual last eastward zero is on a fresh quotient pass.
Its residual one halts and its residual two enters perpetual
growth. The separate stationary alarm compares the original
launch times. It receives no command from this reader.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Grid
open Rebound (digit)
open Stop (detector)

def last (n i j : Nat) := merged n i j / 3^(count i j)
def decision (b : Board) (m : Nat) := check b 0 m m+1

variable {b : Board} {n x y i j m : Nat}

theorem Fit.terminal (a : Fit b n i j x y) : Pass b x y 0 (last n i j) 0 := by
  have g := a.rounds (Nat.le_refl _)
  rw [Nat.sub_self] at g
  exact g

theorem Pass.accepted (v : Pass b x y 0 m 0) (h : b.u≤b.h) :
    digit m=1 ∧ Seen b x y (decision b m) (stop (quote 0 m)) (spot 0 m) := by
  cases v.ready with
  | hot g e _ => exact ⟨e,v.last.step (fun w => by cases w) (yes _ e) (accept g e)⟩
  | cold _ _ l => omega

theorem Pass.rejected (v : Pass b x y 0 m 0) (h : b.h<b.u) (k : Nat) :
    digit m=2 ∧ Seen b x y (decision b m+k) (grow (quote 0 m+k)) (spot 0 m) := by
  cases v.ready with
  | hot _ _ l => omega
  | cold g e _ =>
    refine ⟨e,?_⟩
    induction k with
    | zero => exact v.last.step (fun w => by cases w) (no _ e) (reject g e)
    | succ k ih =>
      rw [←Nat.add_assoc,←Nat.add_assoc]
      exact ih.step (fun w => by cases w) (loop _) ⟨0,rfl,Int.add_zero _⟩

theorem Fit.stops (a : Fit b n i j x y) (h : j≤i) :
    let m := last n i j
    digit m=1 ∧ Seen b x y (decision b m) (stop (quote 0 m)) (spot 0 m) ∧
    decision b m<b.alarm ∧ detector.fires (b.atTick b.alarm) ∧
    ∀t<b.alarm,¬detector.fires (b.atTick t) := by
  have l := a.order.mpr h
  have g := a.terminal
  obtain ⟨d,w⟩ := g.accepted l
  have u := g.ready.room.eastBound (Nat.le_refl _)
  exact ⟨d,w,by unfold decision;omega,March.trace l⟩

theorem Fit.grows (a : Fit b n i j x y) (h : i<j) (k : Nat) :
    let m := last n i j
    digit m=2 ∧ Seen b x y (decision b m+k) (grow (quote 0 m+k)) (spot 0 m) ∧
    ¬detector.eventually b.initial := by
  have l : b.h<b.u := Nat.lt_of_not_ge (fun g => Nat.not_le_of_lt h (a.order.mp g))
  obtain ⟨d,w⟩ := a.terminal.rejected l k
  exact ⟨d,w,March.never l⟩

theorem report (l : i≤n) (p : j≤n) :
    let w := input n i j
    let b := board n i j
    let m := last n i j
    let q := if j≤i then Pc.stop else Pc.grow
    (Halts single done (source w) ↔ detector.eventually (code.row w)) ∧
    (detector.eventually (code.row w) ↔ j≤i) ∧
    watch (boot w) (code.row w) (decision b m)=mark q (spot 0 m) := by
  refine ⟨realizes _,hit l p,?_⟩
  dsimp only
  have a := grid l p
  rw [(transcript l p).1,(transcript l p).2.2]
  split
  · rename_i h;exact (a.stops h).2.1.station
  rename_i h
  exact (a.grows (by omega) 0).2.1.station

theorem deep (k : Nat) :
    let n := k+1
    let x := firstX k
    let y := firstY n k
    let y' := firstY n n
    Pass (board n k k) x y 0 (merged n k k/3^k) 1 ∧
    Pass (board n k n) x y' 0 (merged n k n/3^k) 0 ∧
    detects (input n k k) ∧ ¬detects (input n k n) := by
  have p : k≤k+1 := Nat.le_succ _
  have d : count k k=k+1 := by simp [count]
  have e : count k (k+1)=k := by simp [count,Nat.min_eq_left p]
  have g := (grid p p).rounds (i:=k) (by omega)
  have h := (grid p (Nat.le_refl _)).rounds (i:=k) (by omega)
  rw [d,show k+1-k=1 by omega] at g
  rw [e,Nat.sub_self] at h
  exact ⟨g,h,(hit p p).mpr (Nat.le_refl _),
    fun z => Nat.not_succ_le_self k ((hit p (Nat.le_refl _)).mp z)⟩

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Grid
