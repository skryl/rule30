import Rule30.ForwardLoomSelvedgeAlarm

/-! With the program fixed, varying the initial phase changes
the raw sensor column only at explicitly marked visits. -/
namespace Rule30.ForwardLoom.Selvedge
open HiddenTile.Holly (Phase cost)
open HiddenTile.Holly.Home.Nine

def mismatch (f : Feed) (i a : Phase) (k : Nat) :=
  ¬(active (f k) (state f 0 i k) ↔ active (f k) (state f 0 a k))

variable {x y : Row} {f : Feed} {i a : Phase} {n k : Nat}

theorem level (o : Op) (i a : Phase) :
    heard o i 486≠heard o a 486 ↔ ¬(active o i ↔ active o a) := by
  unfold heard
  by_cases e : cost o.pre=5
  · rw [e,show rhythm 5 486=true by decide]
    by_cases h : active o i <;> by_cases z : active o a <;> simp [h,z]
  have h : ¬active o i := fun u => e u.1
  have z : ¬active o a := fun u => e u.1
  simp [h,z]

theorem Ready.different (g : Ready x f i n) (h : Ready y f a n)
    (u : k<count n) :
    run x (period*k+1438) sensor≠run y (period*k+1438) sensor ↔ k<n ∧ mismatch f i a k := by
  rw [show period*k+1438=anchor k+486 by unfold anchor;omega,
    g.hears _ _ u (by decide),h.hears _ _ u (by decide),level]
  by_cases e : k<n
  · rw [kept _ _ _ _ (by omega),kept _ _ _ _ (by omega),
      Selvedge.quiet,if_pos e, and_iff_right e]
    rfl
  rw [Selvedge.quiet,if_neg e]
  have q (j : Phase) : ¬active (opcode 0) j := fun z => absurd z.1 (by decide)
  simp [e,q]

theorem Ready.agree (g : Ready x f i n) (h : Ready y f a n) (l : k<count n)
    (r : Nat) (q : r<period) (e : r≠1438) :
    run x (period*k+r) sensor=run y (period*k+r) sensor := by
  have c := g.atTick k (by omega)
  have d := h.atTick k (by omega)
  rw [show count n-k=count n-(k+1)+1 by omega,roll] at c d
  rw [run_add,run_add y]
  exact sameRest c d (by unfold period at q;omega) e

theorem Ready.trace (g : Ready x f i n) (h : Ready y f a n) (t : Nat) :
    run x t sensor≠run y t sensor ↔
      ∃k,k<n ∧ t=period*k+1438 ∧ mismatch f i a k := by
  constructor
  · intro e
    by_cases l : t<period*count n
    · let k := t/period
      have b : k<count n := by unfold k period at *;omega
      have s : t=period*k+t%period := (Nat.div_add_mod _ _).symm
      have z : t%period=1438 := by
        apply Decidable.byContradiction
        intro u
        apply e
        rw [s]
        exact g.agree h b _ (Nat.mod_lt _ (by unfold period;decide)) u
      rw [z] at s
      rw [s,g.different h b] at e
      exact ⟨k,e.1,s,e.2⟩
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt l)
    apply False.elim
    apply e
    rw [run_add,run_add y]
    exact g.end.same h.end r
  rintro ⟨k,b,rfl,m⟩
  exact (g.different h (Nat.lt_of_lt_of_le b (fits n))).mpr ⟨b,m⟩

end Rule30.ForwardLoom.Selvedge
