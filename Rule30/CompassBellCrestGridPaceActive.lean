import Rule30.CompassBellCrestGridPace

namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Split.Grid.Pace.Job
variable (a : Job)

theorem grows (p : ¬a.hit) (k : Nat) :
    ∃ t≥k,∃ v,Trip a.seed t (body v) ∧ v.length=2^(a.input.h+1+k) := by
  induction k with
  | zero =>
    have g := a.input.projected
    rw [if_neg p] at g
    exact ⟨_,Nat.zero_le _,_,a.arrived.join (trip (finalStep _ _ g)),
      by rw [growth,expanded,Nat.add_zero,Nat.pow_succ'];simp⟩
  | succ k ih =>
    obtain ⟨t,l,v,r,g⟩ := ih
    have z := Nat.two_pow_pos (a.input.h+1+k)
    exact ⟨_,by rw [bodySize];omega,_,r.join (trip (growing v)),
      by rw [growth,g,←Nat.add_assoc,Nat.pow_succ']⟩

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
  rw [bodySize,g,List.length_nil] at b
  have := Nat.two_pow_pos (a.input.h+1+j)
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
    unfold testAt port;omega
  refine ⟨q,?_⟩
  by_cases p : a.hit
  · rw [decide_eq_true p];exact (a.first p).2.2
  have g := a.active b
  have z : (a.atStep a.testAt).tape.head?≠some true := fun f => a.quiet p _ ⟨q,f⟩
  rw [decide_eq_false p]
  generalize (a.atStep a.testAt).tape=u at *
  rcases u with _|⟨(_|_),_⟩ <;> simp_all

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Split.Grid.Pace.Job
