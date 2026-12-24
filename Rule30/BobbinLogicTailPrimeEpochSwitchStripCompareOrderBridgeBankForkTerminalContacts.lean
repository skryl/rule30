import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalReach

/-! Physical controls at fixed observation dates. The first
outlet travels as a raw bit, then the second appears at the
middle contact on its enabled branch. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal
open Carrier (ray)
set_option maxHeartbeats 2000000

def pair (x : Row) (t k : Nat) := (ray x t k,ray x t (↑(k+1)))

def proposed (y t k : Nat) := ((evolve y t).testBit k,(evolve y t).testBit (k+1))

theorem patterns :
    proposed early 1 527722=(true,false) ∧
    proposed early 3 527722=(false,false) ∧
    proposed middle 1 527722=(false,false) ∧
    proposed middle 3 527722=(true,true) ∧
    proposed middle 4 634884=(true,false) ∧
    proposed late 4 634884=(true,true) ∧
    proposed late 5 645653=(true,false) := by decide +kernel

theorem receive {x : Row} {y t u k : Nat} {a b : Bool}
    (p : ray x t k=ray (tape y) u k)
    (q : ray x t (↑(k+1))=ray (tape y) u (↑(k+1)))
    (g : proposed y u k=(a,b)) : pair x t k=(a,b) := by
  rw [pair,p,q,atRay,atRay]
  exact g

variable {x : Row}

theorem shortPulse (h : Ready x) (r : Nat) :
    pair x (1+visit r) 527722=(!first x,false) ∧
    pair x (3+visit r) 527722=(first x,first x) := by
  obtain ⟨a,b,c,d,_⟩ := patterns
  cases f : first x with
  | false =>
    exact ⟨receive (shortRead h f _ _ _ (by decide)) (shortRead h f _ _ _ (by decide)) a,
      receive (shortRead h f _ _ _ (by decide)) (shortRead h f _ _ _ (by decide)) b⟩
  | true =>
    exact ⟨receive (laterRead h f _ _ _ (by decide)) (laterRead h f _ _ _ (by decide)) c,
      receive (laterRead h f _ _ _ (by decide)) (laterRead h f _ _ _ (by decide)) d⟩

theorem midPulse (h : Ready x) (f : first x=true) (r : Nat) :
    pair x (4+visit r) 634884=(true,second x) := by
  obtain ⟨_,_,_,_,a,b,_⟩ := patterns
  cases e : second x with
  | false =>
    exact receive (midRead h f e _ _ _ (by decide))
      (midRead h f e _ _ _ (by decide)) a
  | true =>
    exact receive (longRead h f e _ _ _ (by decide))
      (longRead h f e _ _ _ (by decide)) b

theorem longPulse (h : Ready x) (f : first x=true) (e : second x=true) (r : Nat) :
    pair x (5+visit r) 645653=(true,false) :=
  receive (longRead h f e _ _ _ (by decide)) (longRead h f e _ _ _ (by decide))
    patterns.2.2.2.2.2.2

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal
