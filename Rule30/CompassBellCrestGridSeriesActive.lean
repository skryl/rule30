import Rule30.CompassBellCrestGridSeriesSource

namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Split.Grid.Series.Bank
variable (a : Bank)

theorem active {j : Nat} (e : Before a.seed j) : (a.atStep j).tape≠[] := by
  intro f
  by_cases p : a.hit
  · have z := a.first p
    have l : j≤a.testAt := Nat.le_of_not_gt (fun u => e _ u z.2)
    have w := z.2.2
    rw [staysEmpty a.seed j _ f l] at w
    contradiction
  obtain ⟨t,l,v,r,g⟩ := a.grows p j
  have w := staysEmpty a.seed j _ f l
  rw [r.1] at w
  have b := congrArg List.length (show body v=[] from w)
  rw [bodySize,List.length_nil] at b
  omega

theorem phaseAt {j : Nat} (e : Before a.seed j) : (a.atStep j).phase.val=j%36 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have g : Before a.seed j := fun i l => e i (by omega)
    have z := a.active g
    rw [atStep,advance,CTS.next]
    split
    · next h => exact False.elim (z h)
    change ((a.atStep j).phase.val+1)%36=_
    rw [ih g]
    omega

theorem candidate :
    (a.atStep a.testAt).phase=target.mark ∧
      (a.atStep a.testAt).tape.head?=some (decide a.hit) := by
  have b : Before a.seed a.testAt := a.live
  have q : (a.atStep a.testAt).phase=target.mark := by
    apply Fin.ext
    rw [a.phaseAt b]
    change a.testAt%36=15
    rw [testAt,synchronized];unfold port;omega
  refine ⟨q,?_⟩
  by_cases p : a.hit
  · rw [decide_eq_true p];exact (a.first p).2.2
  have g := a.active b
  have z : (a.atStep a.testAt).tape.head?≠some true := fun f => a.quiet p _ ⟨q,f⟩
  rw [decide_eq_false p]
  generalize (a.atStep a.testAt).tape=u at *
  rcases u with _|⟨(_|_),_⟩ <;> simp_all

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Split.Grid.Series.Bank
