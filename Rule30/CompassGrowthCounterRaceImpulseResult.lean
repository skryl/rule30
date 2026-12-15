import Rule30.CompassGrowthCounterRaceImpulseEcho

/-!
A nonregular two-input family with an actual terminal
debit as the sole physical source of all later quotient
zeros and of the detector wave. A separate timer can still
suppress the alarm.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Impulse
open Grid (firstX firstY spot quote)
open Rebound (digit)
open Stop (detector)

variable {n i j s : Nat}

def amount (n i j s : Nat) := Grid.merged n i j/3^s

theorem rounds (p : i≤n) (q : j≤n) (h : s≤Grid.count i j) :
    Pass (layout n i j) (Grid.board n i j) 0 (amount n i j s) (Grid.count i j-s) false := by
  have g := (first p q).launch.next
  have a := (Grid.grid p q).total
  change Pass (layout n i j) (Grid.board n i j) 0 (quote (firstX i) (firstY n j))
    (Grid.count i j) false at g
  rw [a] at g
  exact g.repeat h

theorem terminal (p : i≤n) (q : j≤n) :
    Pass (layout n i j) (Grid.board n i j) 0 (Grid.last n i j) 0 false := by
  have g := rounds p q (Nat.le_refl _)
  rw [Nat.sub_self] at g
  exact g

theorem stops (p : i≤n) (q : j≤n) (h : j≤i) :
    let l := layout n i j
    let b := Grid.board n i j
    let m := Grid.last n i j
    digit m=1 ∧
    Seen l (l.fast (Grid.decision b m)) (Grid.stop (quote 0 m)) false (spot 0 m) ∧
    l.fast (Grid.decision b m)<l.alarm ∧ detector.fires (l.row l.alarm) ∧
    ∀t<l.alarm,¬detector.fires (l.row t) := by
  have a := terminal p q
  obtain ⟨e,g⟩ := a.accepted ((Grid.grid p q).order.mpr h)
  have r := a.visit.eastBound (Nat.le_refl _)
  rw [a.visit.clock] at r
  exact ⟨e,g,by unfold Layout.fast at r;unfold Grid.decision Layout.fast;omega,
    (valid p q).first ((criterion ..).mpr h)⟩

theorem grows (p : i≤n) (q : j≤n) (h : i<j) (k : Nat) :
    let l := layout n i j
    let b := Grid.board n i j
    let m := Grid.last n i j
    digit m=2 ∧ Seen l (l.fast (Grid.decision b m)+k) (Grid.grow (quote 0 m+k)) false
      (spot 0 m) ∧ ¬detector.eventually l.initial := by
  have g := (Grid.grid p q).order
  obtain ⟨e,v⟩ := (terminal p q).rejected (by omega) k
  exact ⟨e,v,fun r => Nat.not_le_of_lt h ((hit p q).mp r)⟩

theorem trigger (p : i≤n) (q : j≤n) :
    let l := layout n i j
    Catch l ∧ (detector.eventually (l.row l.day) ↔ j≤i) := by
  refine ⟨(first p q).caught,?_⟩
  constructor
  · rintro ⟨t,h⟩
    exact (hit p q).mp ⟨_,by rwa [Layout.later] at h⟩
  intro h
  have a := valid p q
  refine ⟨(layout n i j).alarm-(layout n i j).day,?_⟩
  rw [Layout.later,Nat.add_sub_of_le (Nat.le_of_lt a.bounds.2.2)]
  exact (a.first ((criterion ..).mpr h)).1

theorem echo (p : i≤n) (q : j≤n) (h : s≤Grid.count i j) :
    let l := layout n i j
    let b := Grid.board n i j
    let m := amount n i j s
    let t := endTime l b m
    l.day<t ∧ Seen l t (Grid.debit 0 m m) false (spot 0 m) ∧
    l.row t (endSite l m)=true ∧ run l.erased (t-l.day) (endSite l m)=false := by
  have v := rounds p q h
  exact ⟨v.visit.echo.1,v.last,v.visit.echo.2⟩

theorem deep (k : Nat) :
    let n := k+1
    let l := layout n k k
    let b := Grid.board n k k
    Catch l ∧ detector.eventually l.initial ∧
    ¬detector.eventually (layout n k n).initial ∧
    ∀s≤k+1,
      let m := amount n k k s
      let t := endTime l b m
      l.day<t ∧ Seen l t (Grid.debit 0 m m) false (spot 0 m) ∧
      l.row t (endSite l m)=true ∧ run l.erased (t-l.day) (endSite l m)=false := by
  have p := Nat.le_succ k
  exact ⟨(first p p).caught,(hit p p).mpr (Nat.le_refl _),
    (grows p (Nat.le_refl _) (Nat.lt_succ_self _) 0).2.2,
    fun s h => echo p p (by simpa [Grid.count] using h)⟩

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Impulse
