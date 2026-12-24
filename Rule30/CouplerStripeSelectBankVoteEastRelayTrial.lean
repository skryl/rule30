import Rule30.CouplerStripeSelectBankVoteEastRelayPair
import Rule30.CouplerStripeSelectBankVoteEastRelayArchive

/-! Two initial bits suffice for all four earlier answer
pairs and for all four immediate versus delayed timing choices
after the restart. The whole earlier address history is held fixed. -/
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

variable {x : Row} {j i : Nat} {p q : Point} {w : Span}

theorem data (h : Seed x j) (g : At x j w i p) (v : Next x j w p q)
    (a b : Bool) :
    ∃y,Flow.Patch y x (edge w q) 2 ∧ Archive x y j w i ∧ Pair x y j i w p q a b := by
  obtain ⟨y,f,s⟩ := fill x j p (last w p q) 2 (fun k => if k=0 then a else b)
  rw [atEdge v.grows] at f
  exact ⟨y,f,save h g v.grows (outside f),pair h g v f (s 0 (by decide)) (s 1 (by decide))⟩

def set (goal phase : Bool) := if goal then phase else !phase

theorem sets (goal phase : Bool) : set goal phase=phase ↔ goal=true := by
  cases goal <;> cases phase <;> decide

theorem control (h : Seed x j) (g : At x j w i p) (v : Next x j w p q)
    (u t : Bool) :
    ∃y a b,Flow.Patch y x (edge w q) 2 ∧ Archive x y j w i ∧
      Pair x y j i w p q a b ∧
      (Immediate y j q (offset w q) ↔ u=true) ∧
      (Immediate y j q (offset w q+1) ↔ t=true) := by
  let a := set u (opens x j p q (offset w q))
  let b := set t (opens (branch x j p q (offset w q) a) j p q (offset w q+1))
  obtain ⟨y,f,r,z⟩ := data h g v a b
  exact ⟨y,a,b,f,r,z,z.firstWait.trans (sets u _),z.nextWait.trans (sets t _)⟩

theorem actual (h : Seed x j) (g : At x j w i p) (v : Next x j w p q) :
    Pair x x j i w p q (Bridge.output x j p (last w p q))
      (Bridge.output x j p (last w p q+1)) :=
  pair h g v (n:=0) (fun _ _ => rfl) rfl rfl

end Rule30.WriteChain.Select.Bank.Vote.East.Relay
