import Rule30.DyadicMask

/-!
Any specified finite sequence of polarity-adjusted instructions
occurs on the single original trajectory. The launch is determined
by the instruction sequence alone. The recorded controller values
satisfy the recurrence of stored-target AND gates.
-/
namespace Rule30.Dyadic
open Diagonal.Packets
open Ground (right)

def compute (x : Bool) (y z : Bits) : Nat → Bool
  | 0 => x
  | i+1 => z i ^^ (compute x y z i && y i)

namespace Tower
variable (c : Tower)

def Runs (m n : Nat) (x : Bool) (y z : Bits) :=
  Same (2*n+1) (c.words.read m) (raw x y z)

def compile (n : Nat) (x : Bool) (y z : Bits) :=
  c.words.dial (raw x y z) (2*n+1)

theorem compiled (n : Nat) (x : Bool) (y z : Bits) :
    c.compile n x y z<2^(2*n+1) ∧ c.Runs (c.compile n x y z) n x y z :=
  ⟨c.words.small _ _,c.words.sees _ _⟩

theorem all_programs (n s : Nat) (x : Bool) (y z : Bits) :
    ∃ m<2^(2*n+1), c.Runs (s+m) n x y z ∧
      ∀ l<2^(2*n+1), c.Runs (s+l) n x y z → m=l :=
  c.words.all_words _ _ _

theorem mask_from_records (m i : Nat) :
    c.opcode m i=c.opcode (c.words.dial (c.words.read m) (2*i)) i := by
  rw [c.words.residue]
  have h := c.opcode_period (m%2^(2*i)) i (m/2^(2*i))
  rwa [Nat.mod_add_div] at h

variable {c} {m n : Nat} {x : Bool} {y z : Bits}

theorem Runs.records (h : c.Runs m n x y z) (i : Nat) (lt : i<n) :
    c.operand m i=y i ∧ c.target m i=z i := by
  have f : c.encoded m (2*i+1)=raw x y z (2*i+1) := h (2*i+1) (by omega)
  have g : c.encoded m (2*i+2)=raw x y z (2*i+2) := h (2*i+2) (by omega)
  rw [encoded,(tags ..).1,(tags ..).1] at f
  rw [encoded,(tags ..).2,(tags ..).2] at g
  exact ⟨f,g⟩

theorem Runs.values (h : c.Runs m n x y z) (i : Nat) (le : i≤n) :
    c.first m i=compute x y z i := by
  induction i with
  | zero => exact h 0 (by omega)
  | succ i ih =>
    obtain ⟨a,b⟩ := h.records i (by omega)
    rw [c.recurrence,a,b,ih (by omega),compute]

theorem Runs.mask (h : c.Runs m n x y z) (i : Nat) (lt : i<n) :
    c.opcode m i=c.opcode (c.words.dial (raw x y z) (2*i)) i := by
  have e : Same (2*i) (c.words.read m) (raw x y z) := fun _ _ => h _ (by omega)
  rw [c.mask_from_records,c.words.congruent e]

/-- At stage i the physical gate polarities are already known from
the first 2*i instruction bits. Position 2*i is the preceding old
target, so varying this bit does not change those polarities. -/
theorem Runs.physical (h : c.Runs m n x y z) (i : Nat) (lt : i<n) :
    let p := c.opcode (c.words.dial (raw x y z) (2*i)) i
    let r := c.atGate m i
    r (c.loc (2*i))=compute x y z i ∧
    r (c.loc (2*i+1))=(y i ^^ p.y) ∧
    r (c.loc (2*i+2))=(z i ^^ p.z ^^ (p.x && y i)) ∧
    right r (c.period (2*i)) (c.loc (2*i+2))=compute x y z (i+1) := by
  dsimp only
  rw [← h.mask i lt,c.feed]
  obtain ⟨a,b⟩ := h.records i lt
  rw [target,a] at b
  rw [operand] at a
  refine ⟨h.values _ (by omega),?_,?_,h.values _ (by omega)⟩
  · exact (show ∀ u p y : Bool, (u ^^ p)=y → u=(y ^^ p) by decide) _ _ _ a
  · exact (show ∀ u p q z : Bool, (u ^^ p ^^ q)=z → u=(z ^^ p ^^ q)
      by decide) _ _ _ _ b

end Tower
end Rule30.Dyadic
