import Rule30.TwoColumnBlindInput

/-! Prune a prefix once it returns inside a set of running labels
whose exits were all already traversed. The proof does not assume
anything about the table outside that set. -/
namespace Rule30.Two.Column.Path.Blind
open Reach
open Ray (Table State Label)
variable {m : Nat} {p : Table m} {s : State m} {i h : Nat}

def seen (p : Table m) (s : State m) (i : Nat) (q : Label m) :=
  ∃ j, j<i ∧ (stateAt p s j).pc=q

def closed (p : Table m) (s : State m) (i : Nat) :=
  seen p s i (stateAt p s i).pc ∧
    ∀ c : State m, seen p s i c.pc →
    ∃ k, k<i ∧ (stateAt p s (k+1)).pc=(step p c).pc

theorem stays (u : closed p s i) (k : Nat) : seen p s i (stateAt p s (i+k)).pc := by
  induction k with
  | zero => exact u.1
  | succ k ih =>
    rw [← Nat.add_assoc,Height.last]
    obtain ⟨j,l,e⟩ := u.2 _ ih
    by_cases d : j+1=i
    · rw [← e,d]
      exact u.1
    exact ⟨j+1,by omega,e⟩

theorem prune (a : First.atStep p s h) (v : i≤h) : ¬closed p s i := by
  intro u
  have f := stays u (h-i)
  rw [Nat.add_sub_of_le v] at f
  obtain ⟨j,l,e⟩ := f
  apply a.2 j (by omega)
  change p (stateAt p s j).pc=.halt
  rw [e]
  exact a.1

end Rule30.Two.Column.Path.Blind
