import Rule30.CouplerStripeSelectBankVoteEastRulerToggle
import Rule30.CouplerStripeSelectBankVoteEastRulerUnique

/-! Two independently decodable encodings of the same
round number. Each word occurs once per period. Neither encoding
requires a per-word load. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Ruler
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

def answers (x : Row) (j : Nat) (p : Point) (q : Nat → Point) (m i : Nat) :=
  bit x j (send p m) (index p (q i))

def flags (x : Row) (j : Nat) (p : Point) (q : Nat → Point) (m i : Nat) :=
  immediate x j (send p m) (index p (q i))

structure Counter (f : Nat → Nat → Bool) : Prop where
  changes : Changes f
  repeats : ∀m n,AtWord f (m+2^n) n (f m)
  enumerates : ∀m n w,∃d : Nat,d<2^n ∧ AtWord f (m+d) n w ∧
    ∀e : Nat,e<2^n → AtWord f (m+e) n w → e=d

variable {x : Row} {j : Nat} {p : Point} {q : Nat → Point}

theorem counter {f : Nat → Nat → Bool} (a : Changes f) : Counter f :=
  ⟨a,fun m _ _ l => a.fixed m l,a.once⟩

theorem Levels.digits (a : Levels x p q) (h : Seed x j) :
    Counter (answers x j p q) ∧ Counter (flags x j p q) := by
  have f (m i : Nat) : Toggles x j p m (2^i) (index p (q i)) := by
    simpa using a.toggles h m i 0
  exact ⟨counter (fun m i => (f m i).answer),counter (fun m i => (f m i).flag)⟩

end Rule30.WriteChain.Select.Bank.Vote.East.Ruler
