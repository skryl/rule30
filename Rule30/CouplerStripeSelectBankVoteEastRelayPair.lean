import Rule30.CouplerStripeSelectBankVoteEastRelayStable
import Rule30.CouplerStripeSelectBankVoteEastRelayFill
import Rule30.CouplerStripeSelectBankVoteEastRelayTiming
import Rule30.CouplerStripeSelectBankVoteEastRelayTime

/-! A physical pair of earlier answers crosses the actual
next launch. Its two values are retained up to a triangular change
of signs. Both new answers choose a subsequent waiting behavior. -/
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

structure Pair (x y : Row) (j i : Nat) (w : Span) (p q : Point) (a b : Bool) : Prop where
  sender : At y j w i p
  choice : Next y j w p q
  receiver : At y j w (i+1) q
  launch : Link y p.tick p.slot p.side
  restart : Link y q.tick q.slot q.side
  source : Chain y j (Depth.slot p.slot) (Bridge.first p)
  channel : Chain y j (Depth.slot q.slot) (Bridge.first q)
  oldPrefix : Before y x j p (last w p q)
  newPrefix : Before y x j q (offset w q)
  oldDates : ∀k : Nat,k≤last w p q+1 → Bridge.date y j p k=Bridge.date x j p k
  newDates : ∀k : Nat,k≤offset w q+1 → Bridge.date y j q k=Bridge.date x j q k
  one : Bridge.output y j p (last w p q)=a
  two : Bridge.output y j p (last w p q+1)=b
  outOne : Bridge.output y j q (offset w q)=(a ^^ sign x j p q (offset w q))
  outTwo : Bridge.output y j q (offset w q+1)=
    (b ^^ sign (branch x j p q (offset w q) a) j p q (offset w q+1))
  firstWait : Immediate y j q (offset w q) ↔ a=opens x j p q (offset w q)
  nextWait : Immediate y j q (offset w q+1) ↔
    b=opens (branch x j p q (offset w q) a) j p q (offset w q+1)

variable {x y : Row} {j i n : Nat} {p q : Point} {w : Span} {a b : Bool}

theorem pair (h : Seed x j) (g : At x j w i p) (v : Next x j w p q)
    (f : Flow.Patch y x (edge w q) n)
    (u : Bridge.output y j p (last w p q)=a)
    (e : Bridge.output y j p (last w p q+1)=b) :
    Pair x y j i w p q a b := by
  subst a b
  have s := outside f
  have l := v.grows
  have q' : Shared (place q (offset w q)+1) y x := s
  have a := stable h g (sender l s)
  have b := stableNext h (ready g) v s
  have r := Route.chain h v.ready (patch (p:=q) (i:=offset w q) f) q
  have old := Bridge.sameSchedule (strict l s) j
  have new := Bridge.sameSchedule q' j
  have f' := f
  rw [←atEdge l] at f'
  exact ⟨a,b,.step a b,Route.origin h (ready g) (slot (sender l s)),
    Route.origin h v.ready (slot s),Route.chain h (ready g) (patch f') p,r,
    old.1,new.1,old.2,new.2,rfl,rfl,letter l q' j,second l q' j,
    trigger l q' r,triggerNext l q' r⟩

end Rule30.WriteChain.Select.Bank.Vote.East.Relay
