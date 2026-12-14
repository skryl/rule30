import Rule30.CompassSweepOrbit

/-!
Suppose all commands avoided address zero. Every step would raise
the lower bound for all remaining addresses by one. Four consecutive
commands suffice for the local argument. The width bound then gives
a contradiction.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Sweep

theorem distinct (n : Nat) : target n≠target (step n) := by
  intro h
  have p := creates n
  rw [h,equal] at p
  contradiction

theorem gap {n j : Nat} (h : j<target n) :
    ¬(n.testBit j=false ∧ n.testBit (j+2)=false) := by
  intro v
  have := minimal v.1 v.2
  omega

theorem edge {n j : Nat} (h : j<target n) (a : j<target (step n))
    (b : j<target (step (step n))) (c : j<target (step (step (step n)))) :
    j+1<target (step n) := by
  by_cases v : j+1=target (step n)
  · have p := distinct n
    have q := distinct (step n)
    have u := gap h
    have w := gap a
    have y := gap b
    have z := gap c
    rw [lower (by omega),lower (i:=j+2) (by omega)] at z
    rw [lower (by omega),upper (i:=j+2) (by omega)] at y z
    rw [lower (by omega),lower (i:=j+2) (by omega)] at w y z
    cases g : n.testBit j <;> cases d : n.testBit (j+2) <;> simp_all
  omega

theorem floor {n : Nat} (h : ∀ m, 0<target (label n m)) (j m : Nat) (a : j≤m) :
    j<target (label n m) := by
  induction j generalizing m with
  | zero => exact h m
  | succ j ih =>
    cases m with
    | zero => omega
    | succ m =>
      have u := ih (m+1) (by omega)
      have v := ih (m+1+1) (by omega)
      have w := ih (m+1+1+1) (by omega)
      rw [succ] at u ⊢
      rw [succ,succ] at v
      rw [succ,succ,succ] at w
      exact edge (ih m (by omega)) u v w

theorem first (n : Nat) : ∃ m, target (label n m)=0 := by
  by_cases p : ∃ m, target (label n m)=0
  · exact p
  have u (m : Nat) : 0<target (label n m) := by
    have a : target (label n m)≠0 := fun h => p ⟨m,h⟩
    omega
  let b := n.log2+1
  have a : blank n b := fun i hi => Watched.short _ _ (by unfold b at hi;omega)
  have v := bound (width a (by unfold b;omega) b)
  have w := floor u (2*b) (2*b) (Nat.le_refl _)
  omega

end Rule30.Rotor.Front.Pair.Compass.Sweep
