import Rule30.CouplerStripeSelectBankVoteEastRulerBlockTransform
import Rule30.CouplerStripeSelectBankVoteEastRulerBlockToggle

/-! At all sparse positions common to a phase and the
comparison, the outputs and the immediate flags both form
complete codes of the current block number. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Block
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray Agree)
attribute [local irreducible] Carrier.ray
open Switch.Register (right Shared Cycle)
attribute [local irreducible] Switch.Register.right
open Bridge (Point place)
attribute [local irreducible] Strip.cutoff Strip.lag Strip.required
open Bridge (Before)

def word (x : Row) (j : Nat) (p : Point) (q : Nat → Point) (r : Point) (m i : Nat) :=
  bit x j (atBlock p r m) (index r (q i))

def waits (x : Row) (j : Nat) (p : Point) (q : Nat → Point) (r : Point) (m i : Nat) :=
  immediate x j (atBlock p r m) (index r (q i))

def Tracks (f g : Nat → Nat → Bool) := ∀u : Nat,
  Preserves f (advance g u) ∧ ∀m t n : Nat,AtWord f m n (f t) →
    (f m n ^^ g (m+u) n)=(f t n ^^ g (t+u) n)

theorem tracks {f g : Nat → Nat → Bool} (a : Counter f) (b : Counter g) :
    Tracks f g :=
  fun u => ⟨preserves a.changes (forward b.changes u),
    fun _ _ _ z => sign a.changes (forward b.changes u) z⟩

structure Codes (x : Row) (j : Nat) (p : Point) (q : Nat → Point) (r : Point) : Prop where
  answers : Counter (word x j p q r)
  decisions : Counter (waits x j p q r)
  change : ∀m i,Change x j p r m (2^i) (index r (q i))

variable {x : Row} {j s e b : Nat} {p r v : Point} {q : Nat → Point}

theorem Phase.codes (d : Phase x s e b r) (a : Base x s e p q) (h : Seed x j) :
    Codes x j p q r := by
  have f (m i : Nat) := half a.toLevels h m i
    (Nat.lt_of_le_of_lt (d.before a h) (a.toLevels.below h i))
  exact ⟨counter (fun m i => (f m i).answer),counter (fun m i => (f m i).flag),f⟩

theorem Codes.turn (c : Codes x j p q r) (d : Codes x j p q v) :
    Tracks (word x j p q r) (word x j p q v) ∧
    Tracks (word x j p q r) (waits x j p q v) ∧
    Tracks (waits x j p q r) (word x j p q v) ∧
    Tracks (waits x j p q r) (waits x j p q v) :=
  ⟨tracks c.answers d.answers,tracks c.answers d.decisions,
    tracks c.decisions d.answers,tracks c.decisions d.decisions⟩

end Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Block
