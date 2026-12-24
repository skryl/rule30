import Rule30.CouplerStripeSelectBankVoteEastRelayStream

/-! A relayed bit is the earlier answer with a fixed sign
for a fixed strict eastern continuation. Handoff times on the two
chains can differ. -/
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

def sign (x : Row) (j : Nat) (p q : Point) (k : Nat) :=
  Bridge.output x j p (gap p q+k) ^^ Bridge.output x j q k

variable {x y : Row} {j k : Nat} {p q : Point}

theorem letter (l : p.slot<q.slot) (h : Shared (place q k+1) y x) (j : Nat) :
    Bridge.output y j q k=(Bridge.output y j p (gap p q+k) ^^ sign x j p q k) := by
  have a : Shared (place p (gap p q+k)+1) y x := by rw [sameSite l];exact h
  have e := Bridge.carried a j (Bridge.date x j q k)
  rw [sameSite l] at e
  rw [Bridge.read,Bridge.sameDate h,sign,Bridge.read x j q]
  exact e

def variant (x : Row) (j : Nat) (p : Point) (i : Nat) (b : Bool) :=
  if Bridge.output x j p i=b then x else Flow.change x (place p i)

theorem force (x : Row) (j : Nat) (p : Point) (i : Nat) (b : Bool) :
    Shared (place p i+1) (variant x j p i b) x ∧ Bridge.output (variant x j p i b) j p i=b := by
  rw [variant]
  split
  · exact ⟨fun _ _ => rfl,by assumption⟩
  next e =>
    refine ⟨Flow.eastern _ _,?_⟩
    rw [Index.flip]
    exact (show ∀a b : Bool,a≠b → (!a)=b by decide) _ _ e

theorem following (l : p.slot<q.slot) (h : Shared (place q k+1) y x) (j : Nat) :
    let b := Bridge.output y j p (gap p q+k)
    Shared (place q (k+1)+1) y (variant x j p (gap p q+k) b) := by
  let b := Bridge.output y j p (gap p q+k)
  obtain ⟨a,e⟩ := force x j p (gap p q+k) b
  have u : Shared (place p (gap p q+k)+1) y (variant x j p (gap p q+k) b) :=
    fun i v => (h i (by rwa [sameSite l] at v)).trans (a i v).symm
  have m := (Bridge.sameOutput u j 0).mp e.symm
  have f := Rise.wider u m
  rw [sameSite l] at f
  rw [show place q (k+1)=place q k-1 from Flow.nextSite _ _]
  exact f

theorem second (l : p.slot<q.slot) (h : Shared (place q k+1) y x) (j : Nat) :
    let b := Bridge.output y j p (gap p q+k)
    Bridge.output y j q (k+1)=
      (Bridge.output y j p (gap p q+k+1) ^^
        sign (variant x j p (gap p q+k) b) j p q (k+1)) := by
  exact letter l (following l h j) j

end Rule30.WriteChain.Select.Bank.Vote.East.Relay
