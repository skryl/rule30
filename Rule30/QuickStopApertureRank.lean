import Rule30.QuickStopApertureGraph

/-! The elimination rank gives an explicit finite margin. No eventual
or bi-infinite recurrence hypothesis is needed. -/
namespace Rule30.Quick.Stop.Free.Port.Aperture

/-- The first interval of codes denotes graph vertices. The next two
intervals are ranks for states close to the left or right end in time. -/
def Ranked (v : Nat → Nat) (s d l h : Nat) :=
  ∀ t,l≤t → t+l≤h →
    v t<s+2*d ∧ (t+1+l≤h →
      (s≤v (t+1) → v (t+1)<s+d → s≤v t ∧ v t<v (t+1)) ∧
      (s+d≤v t → s+d≤v (t+1) ∧ v (t+1)<v t))

theorem interior {v : Nat → Nat} {s d l h : Nat}
    (r : Ranked v s d l h) {t : Nat} (a : l+d≤t) (b : t+(l+d)≤h) :
    v t<s := by
  have aux (k : Nat) : ∀ j,l≤j → j+l≤h → v j=k →
      (s≤k → k<s+d → j+s≤l+k) ∧ (s+d≤k → h+s+d≤j+l+k) := by
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro j e f g
      subst k
      constructor
      · intro q u
        by_cases p : j=l
        · omega
        have z := (r (j-1) (by omega) (by omega)).2 (by omega)
        rw [show j-1+1=j by omega] at z
        obtain ⟨i,m⟩ := z.1 q u
        have y := (ih _ m _ (by omega) (by omega) rfl).1 i (by omega)
        omega
      intro q
      by_cases p : j+l=h
      · omega
      obtain ⟨i,m⟩ := ((r j e f).2 (by omega)).2 q
      have y := (ih _ m _ (by omega) (by omega) rfl).2 i
      omega
  have m := aux (v t) t (by omega) (by omega) rfl
  have u := (r t (by omega) (by omega)).1
  by_cases y : s+d≤v t
  · have := m.2 y;omega
  by_cases q : s≤v t
  · have := m.1 q (by omega);omega
  omega

end Rule30.Quick.Stop.Free.Port.Aperture
