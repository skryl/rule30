import Rule30.TwoColumnHeightBand

/-!
When testing X never chooses between two distinct running labels,
the running control path only observes Y. Actual values and the
first halt may still depend on X. After an upward return in a
positive Y interval, no running state can have Y zero again.
-/
namespace Rule30.Two.Column.Path.Blind
open Reach
open Ray (Table State)
variable {m : Nat} {p : Table m} {s v : State m} {h i j : Nat}

def blind (p : Table m) := ∀ q n z, p q=.decX n z → n=z ∨ p n=.halt ∨ p z=.halt

theorem follows (b : blind p) (e : s.pc=v.pc) (x : 0<s.y) (y : 0<v.y)
    (a : ¬stopped p (step p s)) (c : ¬stopped p (step p v)) :
    (step p s).pc=(step p v).pc ∧ (step p s).y+v.y=(step p v).y+s.y := by
  cases g : p v.pc with
  | decX n z =>
    have f := b _ _ _ g
    unfold stopped at a c
    by_cases u : s.x=0 <;> by_cases t : v.x=0 <;>
      simp [step,e,g,u,t,Nat.add_comm] at a c ⊢
    · exact (f.resolve_right (by simp [a,c])).symm
    exact f.resolve_right (by simp [a,c])
  | _ => simp [step,e,g,Nat.ne_of_gt x,Nat.ne_of_gt y] <;> omega

theorem propagate (b : blind p) (a : First.atStep p s h) (e : i<j)
    (pc : (stateAt p s i).pc=(stateAt p s j).pc)
    (gain : (stateAt p s i).y<(stateAt p s j).y)
    (u : ∀ k, i≤k → k<j → 0<(stateAt p s k).y) (r : Nat) (l : j+r<h) :
    (stateAt p s (i+r)).pc=(stateAt p s (j+r)).pc ∧
    (stateAt p s (i+r)).y<(stateAt p s (j+r)).y := by
  induction r using Nat.strongRecOn with
  | ind r ih =>
    cases r with
    | zero => exact ⟨pc,gain⟩
    | succ r =>
      have w := ih r (by omega) (by omega)
      have x : 0<(stateAt p s (i+r)).y := by
        by_cases f : i+r<j
        · exact u _ (by omega) f
        have z := ih (i+r-j) (by omega) (by omega)
        rw [Nat.add_sub_of_le (Nat.le_of_not_gt f)] at z
        omega
      have t := follows (p:=p) b w.1 x (by omega) (by
        rw [← Height.last];exact a.2 _ (by omega)) (by
        rw [← Height.last];exact a.2 _ (by omega))
      rw [← Nat.add_assoc,← Nat.add_assoc j,Height.last,Height.last p s (j+r)]
      exact ⟨t.1,by omega⟩

theorem falls (b : blind p) (a : First.atStep p s h) {t : Nat}
    (l : t<h) (z : (stateAt p s t).y=0)
    (e : i<j) (r : j≤t) (pc : (stateAt p s i).pc=(stateAt p s j).pc)
    (u : ∀ k, i≤k → k<j → 0<(stateAt p s k).y) :
    (stateAt p s j).y≤(stateAt p s i).y := by
  apply Nat.le_of_not_lt
  intro g
  have f := propagate b a e pc g u (t-j) (by omega)
  rw [Nat.add_sub_of_le r] at f
  omega

end Rule30.Two.Column.Path.Blind
