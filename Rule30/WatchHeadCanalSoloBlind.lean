import Rule30.WatchHeadCanalSoloHandoff

/-! The compensator is independent of the selected bit once the
two preceding column traces are fixed. A change at distance 2t
already lies outside every value used by this construction. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo
namespace Gate

private theorem back {x y : Row} {j : Int}
    (p : x j=y j) (q : x (j+1)=y (j+1))
    (u : ∀i<j+1, Rule30.step x i=Rule30.step y i) :
    ∀i<j,x i=y i := by
  have a (k : Nat) : x (j-↑k)=y (j-↑k) ∧ x (j-↑k+1)=y (j-↑k+1) := by
    induction k with
    | zero => simpa using And.intro p q
    | succ k ih =>
      have s := u (j-↑k) (by omega)
      rw [Rule30.step,Rule30.step,localRule,localRule,ih.1,ih.2] at s
      rw [show j-↑(k+1:Nat)=j-↑k-1 by omega,Int.sub_add_cancel]
      exact ⟨(show ∀a b c : Bool,(a ^^ c)=(b ^^ c) → a=b by decide) _ _ _ s,ih.1⟩
  intro i l
  have v := (a (j-i).toNat).1
  rwa [show j-↑(j-i).toNat=i by omega] at v

variable {t n : Nat} {x y : Row}

theorem blind (c : ∀r<t,run x r (entry t n+↑r)=run y r (entry t n+↑r) ∧
    run x r (entry t n+↑r+1)=run y r (entry t n+↑r+1)) :
    ∀i<entry t n,stage t n x i=stage t n y i := by
  have e (r : Nat) (l : r≤t) : ∀i<entry t n+↑(t-r:Nat),
      run (stage t n x) (t-r) i=run (stage t n y) (t-r) i := by
    induction r with
    | zero =>
      intro i hi
      rw [Nat.sub_zero,restore,restore,dock,dock,
        if_pos (show i<port t n by unfold entry at hi;omega),
        if_pos (show i<port t n by unfold entry at hi;omega)]
    | succ r ih =>
      have g := c (t-(r+1)) (by omega)
      apply back
      · rw [rays _ _ _ _ _ (by omega),rays _ _ _ _ _ (by omega)]
        exact g.1
      · rw [rays _ _ _ _ _ (by omega),rays _ _ _ _ _ (by omega)]
        exact g.2
      intro i hi
      rw [←run,←run,show (t-(r+1)).succ=t-r by omega]
      exact ih (by omega) i (by omega)
  simpa only [Nat.sub_self,Int.natCast_zero,Int.add_zero,run] using e t (Nat.le_refl t)

theorem localAdapter (f : ∀i,entry t n≤i → i<entry t n+2*↑t → x i=y i) :
    ∀i<entry t n,stage t n x i=stage t n y i := by
  apply blind
  intro r l
  constructor <;> exact light_cone (fun i _ _ => f i (by omega) (by omega))

end Gate
end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo
