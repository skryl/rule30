import Rule30.DyadicStock

/-!
Remove the fixed polarities when stating the nonlinear chain. The
mask at operation i depends only on the launch residue mod 4^i.
In particular it is independent of all three inputs to that gate,
including the preceding target that supplied the first input.
-/
namespace Rule30.Dyadic

theorem Mask.ext (p q : Mask) (h : ∀ a b, p.apply a b false=q.apply a b false) : p=q := by
  rcases p with ⟨x,y,z⟩
  rcases q with ⟨a,b,c⟩
  decide +revert +kernel

namespace Tower
variable (c : Tower)

theorem opcode_period (m i k : Nat) : c.opcode (m+2^(2*i)*k) i=c.opcode m i := by
  let l := m+2^(2*i)*k
  apply Mask.ext
  intro a b
  let j := c.pick l i a b false
  have h := c.group m i (k+j)
  have e : m+2^(2*i)*(k+j)=c.launch l i a b false := by
    rw [Nat.mul_add,← Nat.add_assoc];rfl
  dsimp only at h
  rw [e] at h
  have q := c.chosen l i a b false
  rw [q.1,q.2.1,q.2.2.1,q.2.2.2] at h
  exact h

theorem shifted_opcode (m i n : Nat) (le : 2*i≤n) :
    c.opcode (m+2^n) i=c.opcode m i := by
  obtain ⟨k,e⟩ := Nat.pow_dvd_pow 2 le
  rw [e,c.opcode_period]

theorem mask_from_prefix (m i : Nat) :
    c.opcode m i=c.opcode (c.inputs.dial (c.inputs.read m) (2*i)) i := by
  rw [c.inputs.residue]
  have h := c.opcode_period (m%2^(2*i)) i (m/2^(2*i))
  rwa [Nat.mod_add_div] at h

/-- Polarity-adjusted second operand and target. -/
def operand (m i : Nat) := c.second m i ^^ (c.opcode m i).y
def target (m i : Nat) :=
  (c.old m i ^^ (c.opcode m i).z) ^^ ((c.opcode m i).x && c.operand m i)

theorem recurrence (m i : Nat) :
    c.first m (i+1)=(c.target m i ^^ (c.first m i && c.operand m i)) := by
  rw [c.run,target,operand,Mask.apply]
  exact (show ∀ a b z p q t : Bool, (z ^^ t ^^ ((a ^^ p) && (b ^^ q)))=
      (z ^^ t ^^ (p && (b ^^ q)) ^^ (a && (b ^^ q))) by decide) _ _ _ _ _ _

theorem initial_shift (m n : Nat) (lt : 0<n) :
    c.first (m+2^n) 0=c.first m 0 := by
  rw [← c.input_zero,← c.input_zero,c.inputs.prior m n _ lt]

theorem next_operand (m i : Nat) : c.operand (m+2^(2*i+1)) i=(!c.operand m i) := by
  rw [operand,operand,c.shifted_opcode _ _ _ (by omega),
      ← c.input_second,c.inputs.turn,c.input_second]
  cases c.second m i <;> cases (c.opcode m i).y <;> rfl

theorem same_operand (m i n : Nat) (lt : 2*i+1<n) :
    c.operand (m+2^n) i=c.operand m i := by
  rw [operand,operand,c.shifted_opcode _ _ _ (by omega),
      ← c.input_second,c.inputs.prior _ _ _ lt,c.input_second]

theorem next_target (m i : Nat) : c.target (m+2^(2*i+2)) i=(!c.target m i) := by
  rw [target,target,c.shifted_opcode _ _ _ (by omega),
    c.same_operand _ _ _ (by omega),← c.input_old,c.inputs.turn,c.input_old]
  exact (show ∀ a b d : Bool, ((!a) ^^ b ^^ d)=(!(a ^^ b ^^ d)) by decide) _ _ _

theorem same_target (m i n : Nat) (lt : 2*i+2<n) :
    c.target (m+2^n) i=c.target m i := by
  rw [target,target,c.shifted_opcode _ _ _ (by omega),c.same_operand _ _ _ (by omega),
      ← c.input_old,c.inputs.prior _ _ _ lt,c.input_old]

def encoded (m : Nat) := raw (c.first m 0) (c.operand m) (c.target m)

theorem cases_index (j : Nat) :
    j=0 ∨ (∃ i, j=2*i+1) ∨ (∃ i, j=2*i+2) := by
  by_cases e : j=0
  · exact .inl e
  let i := (j-1)/2
  by_cases h : j=2*i+1
  · exact .inr (.inl ⟨i,h⟩)
  exact .inr (.inr ⟨i,by unfold i at *;omega⟩)

def words : Cycle where
  read := c.encoded
  turn := by
    intro m j
    rw [encoded,encoded]
    rcases cases_index j with e|⟨i,e⟩|⟨i,e⟩
    · rw [e,raw,raw,← c.input_zero,← c.input_zero,c.inputs.turn]
    · rw [e,(tags ..).1,(tags ..).1,c.next_operand]
    rw [e,(tags ..).2,(tags ..).2,c.next_target]
  prior := by
    intro m n j hj
    rw [encoded,encoded]
    rcases cases_index j with e|⟨i,e⟩|⟨i,e⟩
    · rw [e,raw,raw,c.initial_shift _ _ (by omega)]
    · rw [e,(tags ..).1,(tags ..).1,c.same_operand _ _ _ (by omega)]
    rw [e,(tags ..).2,(tags ..).2,c.same_target _ _ _ (by omega)]

end Tower
end Rule30.Dyadic
