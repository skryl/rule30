import Rule30.DoubleTapeProbeSupplySource

/-! An earlier written bit affects actual later gates. After just
one intervention all later levels and all their repetitions see
an extra toggle in a nominally quiet window. Their helper cells
are unrestricted. Two dates of the unmodified orbit exhibit the
same effect. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank.Counter.Supply
open Ruler
set_option Elab.async false

variable {x : Row} {i k : Nat} {j : Int}

theorem early (m : Nat) (l : tap k<j) (u : j≤ -8)
    (d : x j≠frame zero (stage k*m) j) :
    Disrupt (frame zero (stage k*m)) x (tap k) (span k) :=
  (blankAt k m).disrupt l (by have := (span.bounds k).2.1;omega) d

/-- Both rows are actual visits. No interventions. -/
theorem natural (l : i<k) (m : Nat) :
    let t := stage k*m
    Rightmost (frame zero (t+stage i)) (frame zero t) (tap i) ∧
    Disrupt (frame zero t) (frame zero (t+stage i)) (tap k) (span k) := by
  have h := rays.shift i (stage k*m)
  exact ⟨h,early m (rays.earlier l) (by have := (tap.bounds i).2;omega) h.1⟩

/-- One change at time t. For every later nominal return of a
deeper detector the change necessarily fires an extra instruction. -/
theorem transmit {t m : Nat} (e : Rightmost x (frame zero t) j)
    (l : tap k<j) (u : j≤ -8) (le : t≤stage k*m) :
    Disrupt (frame zero (stage k*m)) (frame x (stage k*m-t)) (tap k) (span k) := by
  have h := Ruler.front e (stage k*m-t)
  rw [←Ruler.add,Nat.add_sub_of_le le] at h
  exact early m l u h.1

def change (i : Nat) :=
  flip (frame (atStage i) (contact zero base tap i+1)) (tap (i+1))

def altered (i : Nat) := frame (change i) (stage i-(contact zero base tap i+1))

theorem change.single (i : Nat) (j : Int) :
    change i j≠frame (atStage i) (contact zero base tap i+1) j ↔ j=tap (i+1) :=
  flip.single ..

theorem change.reaches (i : Nat) :
    contact zero base tap i<stage i ∧
    atStage (i+1) (tap (i+1))=true ∧ altered i (tap (i+1))=false ∧
    Rightmost (altered i) (atStage (i+1)) (tap (i+1)) := by
  have h := driver.switch i 0
  dsimp only at h
  rw [Ruler.origin,Ruler.origin] at h
  exact ⟨(driver.contact i).before,(atStage.handoff i).2.2.2,h⟩

theorem change.future (l : i+1<k) (m : Nat) :
    let t := stage k*(m+1)
    Disrupt (frame zero t) (frame (altered i) (t-stage (i+1))) (tap k) (span k) := by
  apply transmit (change.reaches i).2.2.2 (rays.earlier l)
    (by have := (tap.bounds (i+1)).2;omega)
  rw [Nat.mul_succ]
  exact Nat.le_trans (stage.mono (Nat.le_of_lt l)) (Nat.le_add_left _ _)

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank.Counter.Supply
