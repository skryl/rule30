import Rule30.FlareLookoutExample
import Rule30.FlareLookoutProof

namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Lookout
open Center.Reverse (word short crop)
open Center (word_bit)
set_option Elab.async false

variable {x : Row} {k : Nat}

theorem motion (h : Ready x) : ∃ i : Nat, i<39 ∧ run x 11 (107+i)≠x (107+i) := by
  apply Classical.byContradiction
  intro b
  have z : Still x 96 39 := by
    intro i l
    exact Classical.byContradiction fun u => b ⟨i,l,u⟩
  obtain ⟨i,v⟩ := installed h
  have e := bound i
  have q := traceCheck _ _ _ z
  rw [excluded] at e
  rcases v with v|v|v <;> rw [v] at q <;> simp [q] at e

theorem changes (h : Ready x) (g : waiting x k) :
    ∃ i : Nat, i<39 ∧ run x (11*(k+1)) (107+i)≠run x (11*k) (107+i) := by
  rw [Nat.mul_succ,run_add]
  exact motion (again h g)

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Lookout
