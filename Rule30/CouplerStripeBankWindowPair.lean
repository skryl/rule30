import Rule30.CouplerStripeBankWindowCost
import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankRelayChain

/-! An installed pair is again installed at every subsequent tick. A four-tick advance updates the second bit by XOR with the first and a fixed sign. -/
namespace Rule30.WriteChain.Bank.Window
open Duplex (Bits)
open Carrier (Agree ray background)
open Strip.Head.Train.Compare.Order
open Strip.Head.Train.Compare.Order.Bridge.Bank (installed displacement target tap)
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 160000

open Strip.Head.Train.Compare.Order.Bridge.Bank (get seed span phase)
open Strip.Head.Train.Compare.Order.Bridge.Bank.Relay (slot record empty)

variable {x : Row} {t : Nat} {q r : Bool}

def pair (x : Row) (t : Nat) (q r : Bool) :=
  installed x t 1 (slot empty 0 q) r

theorem after (h : pair x t q r) (u : Nat) :
    pair x (t+u) (get x t 0 u) (get x t 1 u) := by
  have g : installed x t 1 (slot empty 0 q) r := h
  have b := Bridge.Bank.follows g u
  have e := Bridge.Bank.Relay.congruent t 1 (slot empty 0 q)
  have z := Bridge.Bank.enough t 1 (slot empty 0 q)
  have k : installed x (t+u) 1 (record x (t+u)) (get x t 1 u) :=
    ⟨Bridge.Bank.Relay.canonical (a:=phase t 1 (slot empty 0 q)+u) (by omega) (by omega) b,rfl,Bridge.Bank.feed g u⟩
  unfold pair
  refine Bridge.Bank.Relay.equivalent (z:=slot empty 0 (get x t 0 u)) k ?_
  intro i l
  rw [show i=0 by omega,slot,if_neg (by decide)]
  rfl

def jump (t : Nat) (q r : Bool) := Bridge.Bank.Relay.advance t 0 empty q r

theorem shiftBy {k : Nat} {w : Nat → Bool}
    (h : installed x t (k+1) (slot w k q) r) :
    get x t (k+1) (span k)=Bridge.Bank.Relay.advance t k w q r := by
  have g : Agree (↑(tap (k+1))) (ray x t)
      (ray seed (Bridge.Bank.Relay.position t k w q r)) := Bridge.Bank.Shield.start h
  rw [Bridge.Bank.get,Bridge.Bank.Relay.advance,Bridge.Bank.Relay.record,Carrier.add x,Carrier.add Bridge.Bank.seed]
  exact g.after (span k) _ (Int.le_refl _)

theorem high (h : pair x t q r) : get x t 1 4=jump t q r := by
  have v := shiftBy (k:=0) (x:=x) (t:=t) (q:=q) (r:=r) (w:=empty) h
  rw [show span 0=4 by rfl] at v
  exact v

private theorem form (f : Bool → Bool → Bool) (g : ∀a b : Bool,f (!a) (f a b)=(!b))
    (a b : Bool) : f a b=(b ^^ a ^^ f false false) := by
  have e : ∀u v w z : Bool,
      let k := fun a b : Bool => if a then (if b then z else w) else (if b then v else u)
      (∀a b : Bool,k (!a) (k a b)=(!b)) → ∀a b : Bool,k a b=(b ^^ a ^^ u) := by
    decide +kernel
  have a1 := e (f false false) (f false true) (f true false) (f true true)
  let k := fun a b : Bool => if a then (if b then f true true else f true false)
    else (if b then f false true else f false false)
  have same : k=f := by funext i j; cases i <;> cases j <;> rfl
  change (∀a b : Bool,k (!a) (k a b)=(!b)) → ∀a b : Bool,k a b=(b ^^ a ^^ f false false) at a1
  rw [same] at a1
  exact a1 g a b

theorem add (h : pair x t q r) :
    get x t 1 4=(r ^^ q ^^ jump t false false) :=
  (high h).trans (form (jump t) (Bridge.Bank.Relay.twice t 0 empty) _ _)

end Rule30.WriteChain.Bank.Window
