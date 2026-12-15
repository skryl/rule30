import Rule30.CompassGrowthCounterRaceGatePair

/-!
If the final debit of an accepting pass is paired, all
earlier eastward tests and alternate credit writes in that
pass also pair. The other half follows its own orbit.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Gate
open Grid (Board Room spot)
open Rebound (digit scan)

def Debit (b : Board) (m i : Nat) :=
  ∀z,Shadow m (scan i) z →
    Paired b (Grid.check b 0 m i) (Grid.debit 0 m i) (spot 0 i) z

def Pass (b : Board) (m : Nat) := ∀i,0<i → i≤m → Debit b m i
def Home (b : Board) (m i : Nat) :=
  ∀z,Shadow m (Grid.backTime m i) z →
    Paired b (Grid.west b 0 m i) (Grid.back 0 m i) (Grid.reach 0 m i) z

variable {b : Board} {m i : Nat} {z : Row}

theorem sameDebit (r : Room b 0 m) (l : i≤m) (a : Shadow m (scan i) z) :
    Grid.issue (.debit (digit i)) (spot 0 i) (b.atTick (Grid.check b 0 m i))=
      Grid.issue (.debit (digit i)) (spot 0 i) z := by
  rw [Grid.issue,Grid.issue,Grid.check,a.test l,r.test l]

theorem sameCredit (r : Room b 0 m) (l : i<m) (a : Shadow m (scan i) z) :
    Grid.issue .credit (spot 0 i+1) (b.atTick (Grid.check b 0 m i+1))=
      Grid.issue .credit (spot 0 i+1) (run z 1) := by
  rw [Grid.issue,Grid.issue,Grid.check,a.written l,r.written l]

theorem Debit.prior (r : Room b 0 m) (l : i<m) (p : Debit b m (i+1)) :
    Debit b m i := by
  intro z a
  have d := sameDebit r (Nat.le_of_lt l) a
  have h : scan (i+1)≤Rebound.limit m := by unfold scan Rebound.limit;omega
  have g := p _ (a.carry (Rebound.scanStep i) h)
  rw [Grid.checkNext] at g
  by_cases e : digit i=2
  · have q := a.after (k:=1) (by unfold scan Rebound.limit;omega)
    have v := Paired.step (c:=Grid.credit 0 m i) (z:=run z 1)
      (fun u => by cases u) (Grid.earned _ _ e) (Grid.granted r l e)
      (sameCredit r l a) (q.safe (by unfold scan Rebound.limit;omega))
    refine Paired.step (fun u => by cases u) (Grid.give _ l e) (Grid.grant r l e) d
      (a.safe q.time) (v ?_)
    rw [←run_add,Nat.add_assoc]
    exact g
  exact Paired.step (fun u => by cases u) (Grid.skip _ l e) (Grid.through r l e) d
    (a.safe (by unfold scan Rebound.limit;omega)) g

theorem Debit.all (r : Room b 0 m) (p : Debit b m m) : Pass b m := by
  have q (k i : Nat) (e : i+k=m) : Debit b m i := by
    induction k generalizing i with
    | zero => rw [Nat.add_zero] at e;rwa [e]
    | succ k ih => exact (ih (i+1) (by omega)).prior r (by omega)
  exact fun i _ l => q (m-i) i (by omega)

theorem Debit.end (r : Room b 0 m) (d : digit m=1) : Debit b m m := by
  intro z a
  have g := a.after (k:=1) (by unfold scan Rebound.limit;omega)
  exact Paired.step (fun h => by cases h) (Grid.yes _ d) (Grid.accept r d)
    (sameDebit r (Nat.le_refl _) a) (a.safe g.time) (.stop g.signal)

theorem Debit.turn (r : Room b 0 m) (d : digit m=0) (p : Home b m 0) :
    Debit b m m := by
  intro z a
  have g := p _ (a.carry (k:=17) (by unfold Grid.backTime scan;omega)
    (by unfold Grid.backTime Rebound.limit;omega))
  rw [Grid.westFirst] at g
  exact Paired.step (fun h => by cases h) (Grid.turn _ d) (Grid.away r d)
    (sameDebit r (Nat.le_refl _) a) (a.safe (by unfold scan Rebound.limit;omega)) g

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Gate
