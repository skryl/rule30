import Rule30.CouplerStripeSelectMailboxSendFlow
import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankTrioEntry

/-! All encodings of one result have the same generated addresses. This follows from the first differing site after a half-period. -/
namespace Rule30.WriteChain.Select.Mailbox
open Switch.Register (right Shared Cycle)
open Carrier (ray Agree)
open Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

open Strip.Head.Train.Compare.Order (shift)
open Strip.Head.Train.Compare.Order.Bridge (line Channel)
open Strip.Head.Train.Compare.Order.Bridge.Bank (tap installed displacement)
open Rule30.WriteChain.Bank.Degree (Word)

namespace Send

open Strip.Head.Train.Compare.Order.Bridge.Bank (Active active dest fromTime)
open Bank.Cascade (index)

attribute [local irreducible] Carrier.ray build

/-- Every fixed window eventually agrees for all encodings of the same result. -/
def Parallel (x y : Row) := ∀t : Nat,29≤t → Agree t (ray x t) (ray y t)

theorem parallel (m n : Nat) (w : Word) (c a b : Bool) :
    Parallel (build m n w c a b) (build m n w c false (Logic.q a b)) := by
  intro t l i r
  exact common m n w c a b t i (by unfold offset Logic.edge;omega)

variable {x y : Row} {s n i : Nat} {w : Word} {v z : Bool}

theorem positions (p : Parallel x y) (h : installed x s n w v)
    (g : installed y s n w z) (i : Nat) :
    index x s i=index y s i := by
  let t := 29+dest x s i+fromTime x s i+fromTime y s i
  have a := active h i t (by unfold t;omega)
  have l : dest x s i≤t := by unfold t;omega
  have e : 29≤t := by unfold t;omega
  have b : Active y t (dest x s i) (Strip.Head.Train.Compare.Order.Bridge.Bank.span i) := by
    refine ⟨?_,fun j u => ?_,?_⟩
    · rw [←p t e _ (by omega),a.zero]
    · rw [←p (t+Strip.Head.Train.Compare.Order.Bridge.Bank.span i) (by omega) _ (by omega),←p t e j (by omega),a.lower _ u]
    rw [←p (t+Strip.Head.Train.Compare.Order.Bridge.Bank.span i) (by omega) _ (by omega),←p t e _ (by omega),a.flip]
  exact Strip.Head.Train.Compare.Order.Bridge.Bank.Trio.unique b (active g i t (by unfold t;omega))

theorem address (m n : Nat) (w : Word) (c a b : Bool) (i : Nat) :
    index (build m n w c a b) (whenAt m) i=
      index (build m n w c false (Logic.q a b)) (whenAt m) i :=
  positions (parallel _ _ _ _ _ _) (loaded _ _ _ _ _ _) (loaded _ _ _ _ _ _) i

end Send

end Rule30.WriteChain.Select.Mailbox
