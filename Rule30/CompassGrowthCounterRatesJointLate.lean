import Rule30.CompassGrowthCounterRatesJointSim

/-!
Explicitly locate arbitrarily late return instructions on a binary
launch. The handoff label, moving observation and stationary
detector are all on the same trajectory.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Joint
open Beacon
open Stop (detector)

variable (x y : Nat) (b : Bool)

def source := iterateSource (Two.step program) (early (initial x y b))

theorem introductory {i : Nat} (l : i≤count x y) : source x y b i=early (state x y b i) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [source,Stop.successor]
    rw [source] at ih
    rw [ih (by omega),advanced x y b l]

theorem suffix (a : answer x y b=true) (i : Nat) :
    source x y b (count x y+1+i)=late (Beacon.after (small 1) i) := by
  induction i with
  | zero =>
    rw [Nat.add_zero,source,Stop.successor]
    have f := introductory x y b (Nat.le_refl _)
    rw [source,atEnd,a] at f
    rw [f,bridge]
    rfl
  | succ i ih =>
    rw [←Nat.add_assoc,source,Stop.successor]
    rw [source] at ih
    rw [ih,late_step,Beacon.after,Stop.successor]

def tick (i : Nat) :=
  count x y+5+Beacon.clock (number x y) (small 1) (Beacon.signal 1 i)

theorem late_return (a : answer x y b=true) (i : Nat) :
    let n := number x y
    let t := tick x y i
    let z := run (code.row (input x y b)) t
    let r := returnAt (Beacon.amount 1 i)
    i≤t ∧ source x y b (count x y+1+Beacon.signal 1 i)=late r ∧
      VisitAt n r z ∧
      iterateSource (follow n) (cursor n (small 1),run (row x y b) (count x y+5))
        (Beacon.signal 1 i)=(cursor n r,z) := by
  obtain ⟨e,g,f⟩ := (continued x y b a).later i
  dsimp only
  rw [prepared,tick,run_add,suffix x y b a,Beacon.rearmed]
  exact ⟨by omega,rfl,g,f⟩

theorem release (a : answer x y b=true) (i : Nat) :
    let n := number x y
    let t := tick x y i
    let z := run (code.row (input x y b)) t
    let y' := step z
    let v := press y' n
    let m := Beacon.amount 1 i
    i≤t ∧ y' (Beacon.edge n)=false ∧ v (Beacon.edge n)=true ∧ (∀ j,j≠Beacon.edge n → v j=y' j) ∧
      sampled n (returnAt m) z y'=Task.start false false (3*m) ∧
      sampled n (returnAt m) z v=Task.start false true (3*m) ∧
      ¬detector.eventually (code.row (input x y b)) ∧
      detector.fires (run v (26*n+16)) ∧ ∀ u<26*n+16, ¬detector.fires (run v u) := by
  obtain ⟨d,_,g,_⟩ := late_return x y b a i
  obtain ⟨e,u,v,p,q,_,s⟩ := g.release
  refine ⟨d,e,u,v,p,q,?_,s⟩
  rw [prepared,fires,a]
  decide

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Joint
