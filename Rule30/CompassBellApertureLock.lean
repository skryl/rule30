import Rule30.CompassBellApertureTape
import Rule30.Plan.Pinned

/-!
Nine consecutive high inputs force two upper bits regardless of
what comes from the right. This gives a sharp spacing limit for
using a single low tick to filter Bell's spare NOR pulses.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Aperture
open Plan.Pinned (Held pin_of_alternating nine)

private theorem window (x : Row) (h : ∀ t<9, run x t (-1)=true) :
    run x 9 0=false ∧ run x 9 1=true := by
  let y : Row := fun i => if i≤-1 then decide (i%2=1) else x i
  have pin : Held y (-1) := by
    apply pin_of_alternating
    refine ⟨rfl,?_⟩
    intro j l
    simp only [y,if_pos l,if_pos (show j-1≤-1 by omega)]
    by_cases b : j%2=1
    · rw [decide_eq_false (show (j-1)%2≠1 by omega),decide_eq_true b];rfl
    rw [decide_eq_true (show (j-1)%2=1 by omega),decide_eq_false b];rfl
  have same (t : Nat) (a : t≤9) (i : Int) (b : 0≤i) : run x t i=run y t i := by
    induction t generalizing i with
    | zero => exact (if_neg (show ¬i≤-1 by omega)).symm
    | succ t ih =>
      have e : run x t (i-1)=run y t (i-1) := by
        by_cases q : i=0
        · rw [q,show (0:Int)-1= -1 by decide,h t (by omega),pin t]
        exact ih (by omega) _ (by omega)
      rw [run,run,Rule30.step,Rule30.step,e,ih (by omega) i b,ih (by omega) (i+1) (by omega)]
  rw [same _ (by decide) 0 (by decide),same _ (by decide) 1 (by decide)]
  have z := nine pin
  rw [show (-1:Int)+1=0 by decide,show (-1:Int)+2=1 by decide] at z
  exact z

theorem forced (x : Row) (k : Nat) (h : ∀ t<9, run x (k+t) (-1)=true) :
    run x (k+9) 0=false ∧ run x (k+9) 1=true := by
  rw [run_add]
  apply window
  simpa only [run_add] using h

variable {T : Nat} {w : Tape}

theorem locked (p : 10≤T) (off : ¬Test w) : ¬Test (advance T w) := by
  have v : 3≤T := by omega
  have m : ¬Hit (board T w) := fun u => off ((hit T w).mp u)
  have f := forced (board T w) (T-8) (by
    intro t h
    rw [((aligned T w).follows v m _ (by omega)).read,lamp]
    apply decide_eq_true
    by_cases b : T-8+t<T
    · rw [Nat.mod_eq_of_lt b];omega
    rw [show T-8+t=T by omega,Nat.mod_self];decide)
  rw [show T-8+9=T+1 by omega,run,restart v off] at f
  intro u
  have g := (aligned T (advance T w)).gate.mpr ((hit ..).mpr u)
  rw [f.1] at g
  contradiction

/-- An isolated aperture every thirteen ticks, or more generally
any spacing at least ten, can only report the very first comparison. -/
theorem single (p : 10≤T) (w : Tape) :
    (∃ t, Heard (board T w) t) ↔ Test w := by
  rw [correct T w (by omega)]
  constructor
  · rintro ⟨n,g⟩
    by_cases b : Test w
    · exact b
    have never (k : Nat) : ¬Test (word T w k) := by
      induction k with
      | zero => exact b
      | succ k ih => exact locked p ih
    exact False.elim (never n g)
  exact fun u => ⟨0,u⟩

/-- At spacing nine the next two low bits can both be zero. -/
theorem sharp : First (board 9 (literal 34)) 10 := by
  have w : Waiting 9 (literal 34) 1 := by
    intro k h
    rw [show k=0 by omega,word]
    unfold Test
    decide +kernel
  apply w.first (by decide)
  rw [words,tape,tape]
  unfold Test
  decide +kernel

end Rule30.Rotor.Front.Pair.Compass.Bell.Aperture
