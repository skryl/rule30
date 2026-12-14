import Rule30.Quad.ParityPolarity

/-!
On every orbit, every pair of consecutive visits after the initial
one includes a read that is sensitive to both observed values at the
same site, eight. The two perturbations are alternatives. Neither is
used to run the machine.
-/
namespace Rule30.Quad.Parity.Choice
open Compact (alarm)

variable {x : Row} {a n d t : Nat} {b : Bool}

theorem Test.shift (k : Nat) (h : Test (run x k) t d b) :
    Test x (k+t) d b := by
  refine ⟨Sensitive.shift k h.1,?_⟩
  rw [show k+t-d=k+(t-d) by have := h.1.1;omega,run_add]
  exact h.2

def Dual (x : Row) (t : Nat) :=
  (Test x t 11 false ∧ (Test x t 12 true ∨ Test x t 8 true ∨ Test x t 7 true)) ∨
  (Test x t 7 false ∧ Test x t 9 true)

theorem positive (r : alarm.fires (run (seed a) (date (n+1)))) :
    Dual (seed a) (date (n+1)) := by
  have p := (signal a n).2.2
  rw [show date (n+1)=n*272+238+35 by unfold date;omega] at r ⊢
  rw [run_add] at r
  refine Or.inl ⟨Test.shift _ (firedLow p r),?_⟩
  rcases firedHigh p r with q|q|q
  · exact Or.inl (Test.shift _ q)
  · exact Or.inr (Or.inl (Test.shift _ q))
  exact Or.inr (Or.inr (Test.shift _ q))

theorem following (r : quiet a n) : Dual (seed a) (date (n+1)) := by
  by_cases e : alarm.fires (run (seed a) (date (n+1)))
  · exact positive e
  rw [show date (n+1)=n*272+254+19 by unfold date;omega] at e ⊢
  rw [run_add] at e
  obtain ⟨q,z⟩ := silent (transfer r).1 e
  exact Or.inr ⟨Test.shift _ q,Test.shift _ z⟩

theorem consecutive (a n : Nat) :
    Dual (seed a) (date (n+1)) ∨ Dual (seed a) (date (n+2)) := by
  by_cases r : alarm.fires (run (seed a) (date (n+1)))
  · exact Or.inl (positive r)
  exact Or.inr (following r)

theorem Dual.choices (h : Dual x t) :
    ∃ d e : Nat, 7≤d ∧ d≤12 ∧ 7≤e ∧ e≤12 ∧ d≠e ∧
      Test x t d false ∧ Test x t e true := by
  rcases h with ⟨u,v|v|v⟩|⟨u,v⟩
  · exact ⟨11,12,by decide,by decide,by decide,by decide,by decide,u,v⟩
  · exact ⟨11,8,by decide,by decide,by decide,by decide,by decide,u,v⟩
  · exact ⟨11,7,by decide,by decide,by decide,by decide,by decide,u,v⟩
  exact ⟨7,9,by decide,by decide,by decide,by decide,by decide,u,v⟩

def TwoValues (x : Row) (t : Nat) :=
  ∀ b : Bool, ∃ d : Nat, 7≤d ∧ d≤12 ∧ run x (t-d) 8=b ∧ Consequences x t d 8

theorem Dual.values (h : Dual x t) : TwoValues x t := by
  obtain ⟨d,e,u,v,y,z,_,p,q⟩ := h.choices
  rintro (_|_)
  · exact ⟨d,u,v,p.2,p.1.exact⟩
  exact ⟨e,y,z,q.2,q.1.exact⟩

theorem repeated (a n : Nat) :
    ∃ k : Nat, (k=n+1 ∨ k=n+2) ∧ TwoValues (seed a) (date k) := by
  rcases consecutive a n with p|q
  · exact ⟨n+1,Or.inl rfl,p.values⟩
  exact ⟨n+2,Or.inr rfl,q.values⟩

theorem fresh {a : Nat} (h : a<64) :
    (∀ j≥(8:Int), seed a j=false) ∧
    ∀ u : Nat, ∃ k : Nat, u<date k-12 ∧ date k-7≤u+549 ∧
      TwoValues (seed a) (date k) := by
  constructor
  · intro j hj
    rw [show j=2+↑(j-2).toNat by omega,←word]
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right
      (show 0<2 by decide) (show 6≤(j-2).toNat by omega)))
  intro u
  obtain ⟨k,r,p⟩ := repeated a ((u+11)/272)
  exact ⟨k,by unfold date;omega,by unfold date;omega,p⟩

end Rule30.Quad.Parity.Choice
