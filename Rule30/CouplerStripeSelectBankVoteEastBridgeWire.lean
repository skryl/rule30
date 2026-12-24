import Rule30.CouplerStripeSelectBankVoteEastBridgeJoin

/-! Every delivered answer has a fixed-polarity path to
the corresponding site at a later launch once its strict eastern
input is held fixed. This includes the actual marker. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Bridge
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right Shared Cycle)
attribute [local irreducible] Switch.Register.right Carrier.ray

variable {x y : Row} {j n i : Nat} {p q : Point}

theorem read (x : Row) (j : Nat) (p : Point) (n : Nat) :
    output x j p n=right x (date x j p n) (place p n) := rfl

theorem sameDate (h : Shared (place p n+1) y x) (j : Nat) :
    date y j p n=date x j p n :=
  Flow.equalDate h _ _ _ (by unfold place;omega)

theorem sameOutput (h : Shared (place p n+1) y x) (j t : Nat) :
    output y j p n=output x j p n ↔ right y t (place p n)=right x t (place p n) := by
  rw [read,read,sameDate h]
  exact Rise.same h _ _

theorem carried (h : Shared (place p n+1) y x) (j t : Nat) :
    right y t (place p n)=
      (output y j p n ^^ (output x j p n ^^ right x t (place p n))) := by
  have e := (Switch.Register.flip h t).trans (Switch.Register.flip h (date x j p n)).symm
  rw [read,read,sameDate h]
  exact (show ∀a b c d : Bool,(a ^^ b)=(c ^^ d) → a=(c ^^ (d ^^ b)) by decide) _ _ _ _ e

theorem markerWire (a : Hit x j p q n) (s : Shared (place p n+1) y x) :
    right y q.tick (marker q)=(output y j p n ^^ (!output x j p n)) := by
  rw [a.reached,carried s j,high a]
  simp

theorem afterDelivery (a : Hit x j p q n)
    (s : Shared (place p n+1) y (right x (date x j p n))) :
    right y (q.tick-date x j p n) (marker q)=(y (place p n) ^^ (!output x j p n)) := by
  have b := Switch.Register.flip s (q.tick-date x j p n)
  rw [←Switch.Register.add,Nat.add_sub_of_le (Nat.le_of_lt (arrived a)),high a,←read] at b
  rw [a.reached]
  exact (show ∀a b c : Bool,(a ^^ true)=(b ^^ c) → a=(b ^^ (!c)) by decide) _ _ _ b

end Rule30.WriteChain.Select.Bank.Vote.East.Bridge
