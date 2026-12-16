import Rule30.CopperGuardSuffixCalendar

/-!
With only a natural width and threshold as advice, we can search for a
certificate on the calendar, without executing the putative observer.
-/
namespace Rule30.Copper.GuardSuffix
variable {m : Nat}
variable {α β : Type}

namespace Calendar

variable (c : Calendar α β) (k a : Nat) (x : α) (u : Nat) (xs : List (α × β))

def check : Bool :=
  decide (a≤u) && decide (c.start x≤u) && decide (xs.length=k) &&
  xs.all (c.crosses u) && decide (∀i j : Fin xs.length, c.date (xs.get i)=c.date (xs.get j) → i=j)

theorem checked : c.check k a x u xs=true ↔
    a≤u ∧ c.start x≤u ∧ xs.length=k ∧ c.Packed u xs := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
  constructor
  · rintro ⟨⟨⟨⟨l,b⟩,e⟩,r⟩,f⟩
    exact ⟨l,b,e,r,fun i j h v t => congrArg Fin.val (f ⟨i,h⟩ ⟨j,v⟩ t)⟩
  rintro ⟨l,b,e,r,f⟩
  exact ⟨⟨⟨⟨l,b⟩,e⟩,r⟩,fun i j t => Fin.ext (f _ _ i.isLt j.isLt t)⟩

theorem found (d : c.Dense k) : ∃ t ys, c.check k a x t ys=true := by
  obtain ⟨t,v,ys,g,e⟩ := d (a+c.start x)
  exact ⟨t,ys,(c.checked _ _ _ _ _).mpr ⟨by omega,by omega,e,g⟩⟩

theorem bounded (w : c.Width k a) (h : c.check k a x u xs=true)
    (b : β) (l : c.valid (x,b)=true) : c.date (x,b)≤c.limit u xs := by
  obtain ⟨e,t,r,p⟩ := (c.checked _ _ _ _ _).mp h
  by_cases v : c.date (x,b)≤c.limit u xs
  · exact v
  have m := c.limit_ge u xs
  have f : c.crosses u (x,b)=true := by
    simp only [crosses,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨⟨l,t⟩,by omega⟩
  have q := w u e _ (c.augment u xs p _ f (by omega))
  rw [List.length_cons] at q
  omega

def Deadline (m : Nat) := ∃ r≤m, ∃ n, ∀ y,
  (∃ t ys, c.check r n y t ys=true) ∧
  ∀ t ys, c.check r n y t ys=true → ∀ b, c.valid (y,b)=true → c.date (y,b)≤c.limit t ys

theorem deadline (h : c.Width m a) : c.Deadline m := by
  obtain ⟨r,v,n,w,d⟩ := c.limsup h
  exact ⟨r,v,n,fun y => ⟨c.found r n y d,fun t ys => c.bounded r n y t ys w⟩⟩

end Calendar

end Rule30.Copper.GuardSuffix
