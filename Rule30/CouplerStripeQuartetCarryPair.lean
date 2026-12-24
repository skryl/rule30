import Rule30.CouplerStripeQuartetPair

/-! Two trajectories receive opposite source bits every tick.
As long as the targets keep agreeing or keep disagreeing, a finite
rank strictly decreases with each write. -/
namespace Rule30.WriteChain.Quartet
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

def emit (s : Cell) (b : Bool) : Bool :=
  s.val.testBit 3 ^^ (s.val.testBit 4 || b)

abbrev Depth := Bool → Bool → Nat

def measure (d : Depth) (s : State) (a b : Bool) :=
  (d a b >>> (4*key s)) % 16

def Descent (d : Depth) (s : State) (a b q : Bool) :=
  let i := emit s.1 a
  let j := emit s.2 b
  measure d s a b ≤ (if a=b then 8 else 12) ∧
  ((a ^^ b)=(i ^^ j) → measure d (nextPair s q) i j<measure d s a b)

instance (d : Depth) (s : State) (a b q : Bool) : Decidable (Descent d s a b q) := by
  unfold Descent
  infer_instance

def Checked (d : Depth) (a b : Bool) :=
  ∀i j : Cell,∀q : Bool,Descent d (i,j) a b q

end Rule30.WriteChain.Quartet
