import Rule30.QuickLabel
import Rule30.QuickCutoffRead

/-!
The same two 15-cell patterns work on the capped row.
Through the cutoff their entire traces are unchanged.
Every later tick is silent.
-/
namespace Rule30.Quick.Return.Cutoff

theorem guarded (b : Bool) : Guarded (Label.pattern b) := by
  refine ⟨show (-6:Int)≤ -6 by decide,?_⟩
  intro u p
  have a := Label.subset ((Label.fires b u).mp p).1
  simp only [seen,Bool.and_eq_true] at a
  exact a.1.1.1.1

variable {x : Nat}

theorem pattern (h : Safe x) (limit t : Nat) (b : Bool) :
    (Label.pattern b).fires (run (capped limit x) t) ↔
      t≤limit ∧ (Label.pattern b).fires (run (start x) t) :=
  (guarded b).fires h limit t

theorem output (h : Safe x) (limit t : Nat) (b : Bool) :
    (Label.pattern b).fires (run (capped limit x) t) ↔
      t≤limit ∧ Label.flag (run (start x) t)=true ∧ run (start x) t 4=b := by
  rw [pattern h,Label.fires b (run (start x) t)]

theorem flag (h : Safe x) (limit t : Nat) :
    Label.flag (run (capped limit x) t)=true ↔
      t≤limit ∧ Label.flag (run (start x) t)=true := by
  let y := run (capped limit x) t
  constructor
  · intro a
    have p := (Label.fires (y 4) y).mpr ⟨a,rfl⟩
    have e := (output h limit t _).mp p
    exact ⟨e.1,e.2.1⟩
  rintro ⟨a,p⟩
  exact ((Label.fires _ _).mp ((output h limit t _).mpr ⟨a,p,rfl⟩)).1

theorem first (h : Safe x) {limit t : Nat} {b : Bool} (a : t≤limit)
    (p : Label.flag (run (start x) t)=true) (v : run (start x) t 4=b)
    (q : ∀ i<t, Label.flag (run (start x) i)=false) :
    (Label.pattern b).fires (run (capped limit x) t) ∧
      ∀ i<t, ∀ c, ¬(Label.pattern c).fires (run (capped limit x) i) := by
  refine ⟨(output h _ _ _).mpr ⟨a,p,v⟩,?_⟩
  intro i hi c f
  have e := ((output h _ _ _).mp f).2.1
  rw [q i hi] at e
  contradiction

theorem two (h : Safe x) {limit p q : Nat} {a b : Bool} (hp : p≤limit) (hq : q≤limit)
    (pa : run (start x) p 4=a) (qb : run (start x) q 4=b)
    (r : ∀ t≤limit, Label.flag (run (start x) t)=true ↔ t=p ∨ t=q) (t : Nat) (v : Bool) :
    (Label.pattern v).fires (run (capped limit x) t) ↔ t=p ∧ a=v ∨ t=q ∧ b=v := by
  rw [output h]
  constructor
  · rintro ⟨k,u,y⟩
    rcases (r t k).mp u with e|e
    · exact Or.inl ⟨e,pa.symm.trans (e ▸ y)⟩
    exact Or.inr ⟨e,qb.symm.trans (e ▸ y)⟩
  rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
  · exact ⟨hp,(r _ hp).mpr (Or.inl rfl),pa⟩
  exact ⟨hq,(r _ hq).mpr (Or.inr rfl),qb⟩

end Rule30.Quick.Return.Cutoff
