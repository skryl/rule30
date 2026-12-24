import Rule30.CouplerStripeSelectBankVoteEastRelayInverse

/-! The answers are prefix codes in either direction.
Decoding a finite block uses only the corresponding block, fixed
eastern context, launch points and finite Rule 30 evolution. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Relay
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

variable {n : Nat} {a b : Nat → Bool}

theorem restoreOnly (x : Row) (j : Nat) (p q : Point) (h : ∀k : Nat,k<n → a k=b k) :
    restore x j p q n a=restore x j p q n b := by
  rw [restore,restore,packEqual x j q h]

theorem convertOnly (x : Row) (j : Nat) (p q : Point) (h : ∀k : Nat,k<n → a k=b k) :
    convert x j p q n a=convert x j p q n b := by
  have g : ∀k : Nat,k<gap p q+n → join x j p q a k=join x j p q b k := by
    intro k l
    rw [join,join]
    split
    · rfl
    exact h _ (by omega)
  rw [convert,convert,packEqual x j p g]

theorem inverse (x : Row) (j : Nat) (p q : Point) (l : p.slot<q.slot) (n : Nat) :
    (∀a b : Nat → Bool,(∀k : Nat,k<n → a k=b k) → convert x j p q n a=convert x j p q n b) ∧
    (∀a b : Nat → Bool,(∀k : Nat,k<n → a k=b k) → restore x j p q n a=restore x j p q n b) ∧
    (∀a i,i<n → restore x j p q n (convert x j p q n a) i=a i) ∧
    (∀a i,i<n → convert x j p q n (restore x j p q n a) i=a i) :=
  ⟨fun _ _ h => convertOnly x j p q h,fun _ _ h => restoreOnly x j p q h,
    fun a _ b => restoreReceive x j l a b,fun a _ b => receiveRestore x j l a b⟩

end Rule30.WriteChain.Select.Bank.Vote.East.Relay
