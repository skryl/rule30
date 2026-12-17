import Rule30.GridWireBeat

/-!
No date register and no equality test are needed. Two positive tests
at fixed positions suffice. Which test is guaranteed to fire depends
on the phase of the first difference. Both tests run at every tick.
-/
namespace Rule30.Grid.Wire.Beat

def lit (x : Row) (t : Nat) :=
  bright x t ∨ (run x t 10=true ∧ run x t 13=true)

theorem later (t : Nat) : clock t 10=clock t 4 ∧ clock t 13=clock t 6 := by
  have f : ∀ u : Fin 4,bit u.val 3=bit u.val 4 := by decide
  exact ⟨f ⟨t%4,by omega⟩,rfl⟩

theorem off (t : Nat) : ¬lit (clock 0) t := by
  rw [lit,bright,runs,(later t).1,(later t).2]
  exact fun h => dark t (h.elim id id)

theorem front {w : Digits} {k : Nat} (h : source w 0 k) (t : Nat) :
    Rightmost (run (load w) t) (clock t) (-↑k+↑t) := by
  rw [←runs]
  exact (head h).after t

theorem early {w : Digits} {k : Nat} (h : source w 0 k) (t : Nat) (l : t<k+4) :
    ¬lit (load w) t := by
  have d := (front h t).2
  rw [lit,bright,d _ (by omega),d _ (by omega),d _ (by omega),d _ (by omega),
    (later t).1,(later t).2]
  exact fun g => dark t (g.elim id id)

theorem near {w : Digits} {k : Nat} (h : source w 0 k) (m : k%4=1 ∨ k%4=2) :
    bright (load w) (k+4) := by
  have p := front h (k+4)
  rw [show -↑k+↑(k+4:Nat)=(4:Int) by omega] at p
  have q := (cycle (k+4)).2.2.2.2.mpr (by omega)
  have d := p.1
  have u : clock (k+4) 4=false := by
    rw [←Bool.not_eq_true,(cycle _).2.2.1]
    omega
  rw [u] at d
  exact ⟨(show ∀ a : Bool,a≠false → a=true by decide) _ d,
    (p.2 _ (by decide)).trans q⟩

theorem far {w : Digits} {k : Nat} (h : source w 0 k) (m : k%4=0 ∨ k%4=3) :
    run (load w) (k+10) 10=true ∧ run (load w) (k+10) 13=true := by
  have p := front h (k+10)
  rw [show -↑k+↑(k+10:Nat)=(10:Int) by omega] at p
  have q := (cycle (k+10)).2.2.2.2.mpr (by omega)
  have d := p.1
  have u : clock (k+10) 4=false := by
    rw [←Bool.not_eq_true,(cycle _).2.2.1]
    omega
  rw [(later _).1,u] at d
  exact ⟨(show ∀ a : Bool,a≠false → a=true by decide) _ d,
    (p.2 _ (by decide)).trans ((later _).2.trans q)⟩

theorem window {w : Digits} {k : Nat} (h : source w 0 k) :
    (∀ t<k+4,¬lit (load w) t) ∧
      (lit (load w) (k+4) ∨ lit (load w) (k+10)) := by
  refine ⟨early h,?_⟩
  by_cases m : k%4=1 ∨ k%4=2
  · exact .inl (.inl (near h m))
  exact .inr (.inr (far h (by omega)))

/-- All tape bits can vary independently. There are no unused
positions between them and no requirement on the remainder. -/
theorem positive (w : Digits) : (∃ t,lit (load w) t) ↔ ∃ k,w k=true := by
  constructor
  · rintro ⟨t,h⟩
    by_cases p : ∃ k,w k=true
    · exact p
    rw [empty p] at h
    exact False.elim (off _ h)
  intro p
  obtain ⟨k,h⟩ := first_digit p
  rcases (window h).2 with f|f <;> exact ⟨_,f⟩

end Rule30.Grid.Wire.Beat
