import Rule30.TwoColumnCost

/-!
With two labels, a delayed halt must be the end of a single
countdown. Its length depends on only one of the two input values.
This makes the common cutoff for the entire square effective.
-/
namespace Rule30.Two.Column.Path.Twin
open Reach
open Ray (Table Label State)
open Reach.First (atStep)
variable {p : Table 1} {s : State 1} {h : Nat}

theorem next (a : atStep p s (h+1)) : atStep p (step p s) h :=
  ⟨a.1,fun j l => a.2 (j+1) (by omega)⟩

theorem stay (a : atStep p s (h+2)) : (step p s).pc=s.pc := by
  let r := (iterateSource (step p) s (h+2)).pc
  have e : p r=.halt := a.1
  have g : (step p s).pc≠r := fun k => a.2 1 (by omega)
    (show p (step p s).pc=.halt by rw [k,e])
  have v : s.pc≠r := fun k => a.2 0 (by omega)
    (show p s.pc=.halt by rw [k,e])
  exact (by decide : ∀ i j k : Fin 2, i≠k → j≠k → i=j) _ _ _ g v

def exit (p : Table 1) (s : State 1) (n : Nat) :=
  ∃ r, p r=.halt ∧
    ((p s.pc=.decX s.pc r ∧ s.x=n) ∨ (p s.pc=.decY s.pc r ∧ s.y=n))

theorem delayed (a : atStep p s (h+2)) : exit p s (h+1) := by
  induction h generalizing s with
  | zero =>
    have u := stay a
    have v : p (step p (step p s)).pc=.halt := a.1
    have f : p s.pc≠.halt := a.2 0 (by omega)
    cases s with
    | mk q x y =>
      rw [step,u] at v
      simp only [step,Config.pc,Config.x,Config.y] at u
      simp only [exit,Config.pc,Config.x,Config.y] at f ⊢
      cases g : p q <;> simp only [g] at u v
      · exact False.elim (f (u ▸ v))
      · exact False.elim (f (u ▸ v))
      · rename_i n z
        cases x with
        | zero =>
          simp [step,g] at u v
          exact False.elim (f (u ▸ v))
        | succ x =>
          simp [step,g] at u v
          subst n
          by_cases b : x=0
          · exact ⟨z,by simpa [b] using v,Or.inl ⟨rfl,by omega⟩⟩
          exact False.elim (f (by simpa [b] using v))
      · rename_i n z
        cases y with
        | zero =>
          simp [step,g] at u v
          exact False.elim (f (u ▸ v))
        | succ y =>
          simp [step,g] at u v
          subst n
          by_cases b : y=0
          · exact ⟨z,by simpa [b] using v,Or.inr ⟨rfl,by omega⟩⟩
          exact False.elim (f (by simpa [b] using v))
      · contradiction
  | succ h ih =>
    obtain ⟨r,k,g⟩ := ih (next a)
    rw [stay a] at g
    refine ⟨r,k,?_⟩
    rcases g with ⟨d,l⟩|⟨d,l⟩
    · refine Or.inl ⟨d,?_⟩
      simp only [step,d] at l
      split at l <;> simp only at l <;> omega
    refine Or.inr ⟨d,?_⟩
    simp only [step,d] at l
    split at l <;> simp only at l <;> omega

theorem bound (a : atStep p s h) : h≤max s.x s.y+1 := by
  match h with
  | 0 | 1 => omega
  | h+2 =>
    obtain ⟨_,_,g⟩ := delayed a
    rcases g with ⟨_,l⟩|⟨_,l⟩ <;> omega

theorem cutoff (q : Label 1) (b : Nat) : complete q b (b+1) := by
  rintro p s _ ⟨v,u⟩ h a
  have := bound a
  omega

end Rule30.Two.Column.Path.Twin
