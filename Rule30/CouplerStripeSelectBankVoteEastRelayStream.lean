import Rule30.CouplerStripeSelectBankVoteEastRelayMode

/-! The answer stream after a new launch is an invertible
prefix transformation of the earlier stream beginning at the new
payload. This is true for each possible length and western tail. -/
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

def Same (y x : Row) (j : Nat) (p : Point) (start n : Nat) :=
  ∀i : Nat,i<n → Bridge.output y j p (start+i)=Bridge.output x j p (start+i)

variable {x y : Row} {j i n : Nat} {p q : Point}

theorem segment (h : Shared (place p i+1) y x) (j n : Nat) :
    Same y x j p i n ↔ Shared (place p (i+n)+1) y x := by
  have g : Shared (Depth.slot p.slot+1) y x := fun r b => h r (by unfold place Flow.site;omega)
  rw [←Bridge.before g j]
  constructor
  · intro s r l
    by_cases b : r<i
    · exact (Bridge.sameSchedule h j).1 _ b
    have e := s (r-i) (by omega)
    rwa [Nat.add_sub_of_le (by omega)] at e
  exact fun f r l => f _ (by omega)

theorem overlap (l : p.slot<q.slot) (h : Shared (Depth.slot q.slot+1) y x) (j n : Nat) :
    Same y x j p (gap p q) n ↔ Before y x j q n := by
  have e : place p (gap p q)=Depth.slot q.slot := by
    simpa [place,Flow.site] using sameSite l 0
  have g : Shared (place p (gap p q)+1) y x := by rw [e];exact h
  rw [segment g j n,Bridge.before h j,sameSite l]

theorem gapFirst (l : p.slot<q.slot) (h : Shared (Depth.slot q.slot+1) y x)
    (j : Nat) (b : Same y x j p (gap p q) n) :
    Bridge.output y j p (gap p q+n)=Bridge.output x j p (gap p q+n) ↔
      Bridge.output y j q n=Bridge.output x j q n := by
  have e := (Bridge.before h j n).mp ((overlap l h j n).mp b)
  have g : Shared (place p (gap p q+n)+1) y x := by rw [sameSite l];exact e
  rw [Bridge.sameOutput g j 0,Bridge.sameOutput e j 0,sameSite l]

end Rule30.WriteChain.Select.Bank.Vote.East.Relay
