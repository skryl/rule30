import Rule30.WatchHeadCanalLaneGrowthSimulation

/-! The last mismatch with a translation by 36 marks elapsed
time. Every command label on the four installations is unique. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Lane.Growth

private def moved (x : Row) : Row := fun i => x (i+36)

private theorem transport (x : Row) (t : Nat) :
    run (moved x) t=moved (run x t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    funext i
    rw [run,ih,moved,run,Rule30.step,Rule30.step]
    simp only [moved]
    congr 2 <;> omega

variable (n : Nat)

private theorem marker (a b : Bool) :
    Rightmost (place n a b) (moved (place n a b)) (root 0 n+20) := by
  have h := high n a b
  constructor
  · rw [moved,show root 0 n+20+36=root 0 n+↑(56:Nat) by omega,
      show root 0 n+20=root 0 n+↑(20:Nat) by omega,h,h]
    cases a <;> cases b <;> decide +kernel
  intro i hi
  obtain ⟨v,rfl⟩ : ∃ v : Nat,i=root 0 n+↑v := ⟨(i-root 0 n).toNat,by omega⟩
  rw [moved,show root 0 n+↑v+36=root 0 n+↑(v+36:Nat) by omega,
    h,h,body,body,if_neg (by omega),if_neg (by omega)]
  exact railEq rfl (by omega)

theorem unique {a b c d : Bool} {t u : Nat}
    (e : run (place n a b) t=run (place n c d) u) : t=u ∧ a=c ∧ b=d := by
  have h := (marker n a b).after t
  have g := (marker n c d).after u
  rw [transport,e] at h
  rw [transport] at g
  have l := h.unique g
  have f : t=u := by omega
  subst u
  have p : place n a b=place n c d := by
    apply Classical.byContradiction
    intro q
    have z (i : Int) (m : i>root 0 n+17) : place n a b i=place n c d i := by
      have := pinBounds a
      have := pinBounds c
      rw [low _ _ _ _ (by omega) (by omega),low _ c _ _ (by omega) (by omega)]
    exact run_ne_of_bounded q z t e
  have j : a=c := by rw [←(original n a b).1,p,(original n c d).1]
  subst c
  have k : (!b)=(!d) := by rw [←(original n a b).2,p,(original n a d).2]
  exact ⟨rfl,rfl,by simpa using k⟩

theorem functional {s q : CTS.Config program} {x : Row}
    (h : (simulation n).Rel s x) (g : (simulation n).Rel q x) : s=q := by
  obtain ⟨a,b,k,rfl,rfl,_⟩ := h
  obtain ⟨c,d,m,rfl,e,_⟩ := g
  obtain ⟨j,rfl,rfl⟩ := unique n e
  have p : k=m := by
    rcases Nat.lt_trichotomy k m with l|l|l
    · have := increasing a b l;omega
    · exact l
    have := increasing a b l;omega
  rw [p]

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Lane.Growth
