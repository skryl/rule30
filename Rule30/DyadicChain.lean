import Rule30.DyadicGate

/-!
A fixed chain of overlapping nonlinear updates on one orbit.
The target of operation i is the first operand of operation i+1
at exactly the same tick and on exactly the same moving ray.
Every finite prescription for the incoming bit, second operands and
old target values occurs once per launch cycle.
-/
namespace Rule30.Dyadic
open Diagonal.Packets
open Ground (right)

/-- Measured in checkpoints. Consecutive durations are 1, 4, 16, ... -/
def start : Nat → Nat
  | 0 => 0
  | i+1 => start i+2^(2*i)

def raw (x : Bool) (y z : Bits) : Bits
  | 0 => x
  | i+1 => if i%2=0 then y (i/2) else z (i/2)

theorem tags (x : Bool) (y z : Bits) (i : Nat) :
    raw x y z (2*i+1)=y i ∧ raw x y z (2*i+2)=z i := by
  constructor
  · rw [raw,if_pos (by omega),show 2*i/2=i by omega]
  · rw [raw,if_neg (by omega),show (2*i+1)/2=i by omega]

namespace Tower
variable (c : Tower)

def atGate (m i : Nat) := c.state (m+start i)
def first (m i : Nat) := c.atGate m i (c.loc (2*i))
def second (m i : Nat) := c.atGate m i (c.loc (2*i+1))
def old (m i : Nat) := c.atGate m i (c.loc (2*i+2))
def opcode (m i : Nat) := (c.focus (m+start i) (2*i)).mask

theorem handoff (m i : Nat) :
    right (c.atGate m i) (c.period (2*i)) = c.atGate m (i+1) := by
  rw [atGate,atGate,start,period,c.step,Nat.add_assoc]

theorem feed (m i : Nat) :
    right (c.atGate m i) (c.period (2*i)) (c.loc (2*i+2))=c.first m (i+1) := by
  rw [c.handoff,first,show 2*(i+1)=2*i+2 by omega]

/-- Vary the launch by whole visit periods of this gate. Its mask
remains unchanged, while the three input sites visit all eight states. -/
theorem group (m i k : Nat) :
    let l := m+2^(2*i)*k
    c.first l (i+1)=(c.opcode m i).apply (c.first l i) (c.second l i) (c.old l i) := by
  have h := c.panel (m+start i) (2*i) k
  dsimp only at h
  rw [show m+start i+2^(2*i)*k=m+2^(2*i)*k+start i by omega] at h
  dsimp only
  rw [← c.feed]
  exact h

theorem run (m i : Nat) :
    c.first m (i+1)=(c.opcode m i).apply (c.first m i) (c.second m i) (c.old m i) := by
  simpa using c.group m i 0

def lags (j : Nat) := c.stride*start ((j-1)/2)

/-- Schedule of initial operand and then two fresh raw operands
per gate, in the order x, y₀, z₀, y₁, z₁, ... -/
def inputs := c.observe c.lags

theorem input_zero (m : Nat) : c.inputs.read m 0=c.first m 0 := by
  change right (c.state m) (c.stride*start ((0-1)/2)) (c.loc 0)=_
  rw [c.step]
  rfl

theorem input_second (m i : Nat) : c.inputs.read m (2*i+1)=c.second m i := by
  change right (c.state m) (c.stride*start ((2*i+1-1)/2)) _=_
  rw [c.step,show (2*i+1-1)/2=i by omega]
  rfl

theorem input_old (m i : Nat) : c.inputs.read m (2*i+2)=c.old m i := by
  change right (c.state m) (c.stride*start ((2*i+2-1)/2)) _=_
  rw [c.step,show (2*i+2-1)/2=i by omega]
  rfl

def Reads (m n : Nat) (x : Bool) (y z : Bits) :=
  c.first m 0=x ∧ ∀ i<n, c.second m i=y i ∧ c.old m i=z i

theorem layout (m n : Nat) (x : Bool) (y z : Bits) :
    c.Reads m n x y z ↔ Same (2*n+1) (c.inputs.read m) (raw x y z) := by
  constructor
  · intro h j hj
    by_cases e : j=0
    · subst j;rw [c.input_zero,raw,h.1]
    let i := (j-1)/2
    have a := h.2 i (by unfold i;omega)
    rcases (by unfold i;omega : j=2*i+1 ∨ j=2*i+2) with l|l
    · rw [l,c.input_second,a.1,(tags x y z i).1]
    rw [l,c.input_old,a.2,(tags x y z i).2]
  intro h
  refine ⟨(c.input_zero m).symm.trans (h 0 (by omega)),?_⟩
  intro i hi
  rw [← c.input_second,← c.input_old,h _ (by omega),h _ (by omega)]
  exact tags _ _ _ _

theorem every_record (n s : Nat) (x : Bool) (y z : Bits) :
    ∃ m<2^(2*n+1), c.Reads (s+m) n x y z ∧
      ∀ l<2^(2*n+1), c.Reads (s+l) n x y z → m=l := by
  obtain ⟨m,lt,h,w⟩ := c.inputs.all_words (raw x y z) (2*n+1) s
  exact ⟨m,lt,(c.layout _ _ _ _ _).mpr h,fun l hl e => w l hl ((c.layout ..).mp e)⟩

end Tower
end Rule30.Dyadic
