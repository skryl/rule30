import Rule30.CouplerStripeSelectMailboxSendAddress

/-! Agreement on the expanding prefix fixes the first command at each settled rank, including its date and the change in the receiver bit. -/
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

open Bank (flag memory interval)
open Bank.Cascade (index settledAt)
open Bank.Response (Live changed)
attribute [local irreducible] Carrier.ray build index settledAt

variable {x y : Row} {s r t j p n : Nat} {w : Word} {v z : Bool}

theorem matchNext (a : Parallel x y) (h : Live x s j p) (g : Live y r j p)
    (l : s≤t) (b : r≤t) (u : j+29≤t) :
    Bank.Response.next x j p t=Bank.Response.next y j p t := by
  have same (k : Nat) (m : t<k) : flag x j k ↔ flag y j k := by
    rw [flag,flag,memory,memory,a (k+1) (by omega) _ (by omega),
      a (k+1) (by omega) _ (by omega)]
  have e := Bank.Cascade.emits (Bank.Response.returns h l).1
  have f := Bank.Cascade.emits (Bank.Response.returns g b).1
  apply Nat.le_antisymm
  · exact e.2.2 _ f.1 ((Bank.Cascade.actual h.active (Nat.le_trans l (Nat.le_of_lt f.1))).mpr
      ((same _ f.1).mpr (Bank.Cascade.pair f.2.1)))
  exact f.2.2 _ e.1 ((Bank.Cascade.actual g.active (Nat.le_trans b (Nat.le_of_lt e.1))).mpr
    ((same _ e.1).mp (Bank.Cascade.pair e.2.1)))

theorem matchChange (a : Parallel x y) (h : Live x s j p) (g : Live y r j p)
    (l : s≤t) (b : r≤t) (u : j+29≤t) :
    changed x j p t=changed y j p t := by
  have m := (Bank.Response.returns g b).1.1
  rw [changed,changed,Bank.Response.out,Bank.Response.out,matchNext a h g l b u,
    a t (by omega) _ (by omega),a _ (by omega) _ (by omega)]

theorem matchBit (a : Parallel x y) (h : installed x s n w v)
    (g : installed y s n w z) (i u : Nat)
    (l : settledAt x s i≤s+u) (b : settledAt y s i≤s+u)
    (d : index y s i+29≤s+u) :
    Bank.Response.bit x s i u=Bank.Response.bit y s i u := by
  have e := Bank.Response.live h i
  have f := Bank.Response.live g i
  rw [positions a h g] at e
  rw [Bank.Response.bit,Bank.Response.bit,positions a h g]
  unfold settledAt at l b
  exact matchChange a e f (by omega) (by omega) d

end Send

end Rule30.WriteChain.Select.Mailbox
