import Rule30.MovingReelBobbinTime
import Rule30.CompassGrowthCounterRaceCode

/-!
Use the two approaching Race fronts as the two compressed depths.
Their fixed test sites are read once per simultaneous generation.
-/
namespace Rule30.MovingReel.Peel
open ForwardLoom.Bobbin (source)
open ForwardLoom.Bobbin.Fifo
open ForwardLoom.Bobbin.Fifo.Depth (stops infinite)
open HiddenTile.Ivy.Fifo (Word line)
open Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates
open Rotor.Front.Pair.Compass.Growth.Counter.Stop (detector)

def west (i : Nat) := List.ofFn fun k : Fin (-Race.start i).toNat =>
  Race.lower i (Race.start i+↑k.val)
def east (j : Nat) := List.ofFn fun k : Fin (Race.head j+3).toNat =>
  Race.upper j k.val

theorem split (i j : Nat) : Race.patch i j=west i++east j := by
  have a : Race.start i<0 := by unfold Race.start; omega
  have b : 0<Race.head j := by unfold Race.head; omega
  apply List.ext_getElem
  · simp only [Race.patch,west,east,List.length_ofFn,List.length_append]; omega
  intro k p q
  by_cases l : k<(west i).length
  · rw [List.getElem_append_left l]
    simp only [west,List.length_ofFn] at l
    simp only [Race.patch,west,List.getElem_ofFn,Race.seed,if_pos
      (by omega : Race.start i+↑k<0)]
  rw [List.getElem_append_right (Nat.le_of_not_gt l)]
  simp only [west,List.length_ofFn] at l
  simp only [Race.patch,west,east,List.getElem_ofFn,List.length_ofFn,
    Race.seed,if_neg (by omega : ¬Race.start i+↑k<0)]
  congr 1
  omega

theorem physical (i j : Nat) :
    stops (input i j) ↔ detector.eventually (Race.seed i j) := by
  rw [order,Race.verdict]

theorem first {i j : Nat} (h : stops (input i j)) :
    detector.fires (run (Race.seed i j) (286*j+26)) ∧
    ∀t<286*j+26,¬detector.fires (run (Race.seed i j) t) :=
  Race.wins ((order _ _).mp h)

theorem silent {i j : Nat} (h : ¬stops (input i j)) (t : Nat) :
    ¬detector.fires (run (Race.seed i j) t) := fun g=>h ((physical _ _).mpr ⟨t,g⟩)

/-- No finite automaton, even on the promise of a legal physical
patch, recognizes the eventual event from the initial patch. -/
theorem nonregularPhysical (m : Nat) (f : Fin m → Bool → Fin m) (q : Fin m)
    (accept : Fin m → Prop) :
    ¬∀i j,accept ((Race.patch i j).foldl f q) ↔ detector.eventually (Race.seed i j) := by
  intro h
  apply infinite m _ (distinct f q accept west east ?_)
  intro i j
  rw [←split,h,physical]

/-- Test positions are fixed. They drive the branch classification
while both operands are present. -/
theorem reads {i j n : Nat} (a : n≤i) (b : n≤j) :
    queue i j n=pairAt (i-n) (j-n) ∧
    Race.Rel (Race.initial (i-n) (j-n)) (run (Race.seed i j) (286*n)) ∧
    run (Race.seed i j) (286*n+26) 1=decide (n=j) ∧
    (n<j → run (Race.seed i j) (286*n+53) 3=decide (n≠i)) :=
  ⟨(generation i j n).trans (together a b),.beginAt _ _ _ a b,
    (Race.yGate a b).1,fun l=>(Race.xGate a l).1⟩

theorem passed {i j n : Nat} (a : n≤i) (b : n≤j)
    (y : run (Race.seed i j) (286*n+26) 1=false)
    (x : run (Race.seed i j) (286*n+53) 3=true) :
    n+1≤i ∧ n+1≤j ∧ queue i j (n+1)=pairAt (i-(n+1)) (j-(n+1)) ∧
    (∀t<286*(n+1),¬detector.fires (run (Race.seed i j) t)) := by
  have p : n<j := by
    rw [(reads a b).2.2.1,decide_eq_false_iff_not] at y
    omega
  have d : n<i := by
    rw [(reads a b).2.2.2 p,decide_eq_true_eq] at x
    omega
  exact ⟨d,p,(reads d p).1,fun t h=>Race.safe (by unfold Race.due;omega)⟩

theorem accepts {i j n : Nat} (a : n≤i) (b : n≤j)
    (y : run (Race.seed i j) (286*n+26) 1=true) :
    (∀t,line source (input i j) t=[] ↔ finishAt i j≤t) ∧
    detector.fires (run (Race.seed i j) (286*n+26)) ∧
    ∀t<286*n+26,¬detector.fires (run (Race.seed i j) t) := by
  rw [(reads a b).2.2.1,decide_eq_true_eq] at y
  subst n
  exact ⟨emptied a,Race.wins a⟩

theorem rejects {i j n : Nat} (a : n≤i) (b : n≤j)
    (y : run (Race.seed i j) (286*n+26) 1=false)
    (x : run (Race.seed i j) (286*n+53) 3=false) :
    (∀t,line source (input i j) t≠[]) ∧
    (∀t,¬detector.fires (run (Race.seed i j) t)) := by
  have p : n<j := by
    rw [(reads a b).2.2.1,decide_eq_false_iff_not] at y
    omega
  rw [(reads a b).2.2.2 p,decide_eq_false_iff_not] at x
  have h : i<j := by omega
  exact ⟨never h,fun t q=>Race.quiet h ⟨t,q⟩⟩

end Rule30.MovingReel.Peel
