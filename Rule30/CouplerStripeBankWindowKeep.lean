import Rule30.CouplerStripeBankWindowErase
import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankTrioOrbit

/-! The upper input remains readable on an eastern ray even if its western copy is erased. Both cases start the infinite sequence of clock operations. -/
namespace Rule30.WriteChain.Bank.Window
open Duplex (Bits)
open Carrier (Agree ray background)
open Strip.Head.Train.Compare.Order
open Strip.Head.Train.Compare.Order.Bridge.Bank (installed displacement target tap)
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

open Strip.Head.Train.Compare.Order.Bridge.Bank.Relay (empty)

theorem tip (q r : Bool) (t : Nat) :
    Coupler.Stripe.Tail (Coupler.Stripe.ray (pins q r) t) (pins q r) 119 := by
  have b : ∀j : Int,119<j → pins q r j=false := by
    intro j l
    rw [pins,if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega)]
  induction t with
  | zero => rw [Coupler.Stripe.atZero];exact fun _ _ => rfl
  | succ t ih =>
    intro i l
    rw [Coupler.Stripe.onRay,ih i l,ih _ (by omega),ih _ (by omega),
      b (i+1) (by omega),b (i+2) (by omega)]
    simp [localRule]

theorem copy (q r : Bool) (t : Nat) :
    run (pins q r) t (118+↑t)=(r ^^ decide (t%2=1)) := by
  change Coupler.Stripe.ray _ _ 118=_
  induction t with
  | zero => rw [Coupler.Stripe.atZero,(literalPins _ _).2.1];simp
  | succ t ih =>
    have g := (tip q r t 119 (by decide)).trans (literalPins q r).2.2
    rw [Coupler.Stripe.onRay,ih,show (118:Int)+1=119 by decide,g,localRule,Bool.true_or]
    rcases show t%2=0 ∨ t%2=1 by omega with e|e
    · rw [decide_eq_false (by omega : ¬t%2=1),decide_eq_true (by omega)];simp
    rw [decide_eq_true e,decide_eq_false (by omega)]
    cases r <;> decide

theorem twoDirections (q : Bool) (t : Nat) :
    let x := pins q false
    let y := pins q true
    run x t (118+↑t)≠run y t (118+↑t) ∧
    (run x t (118-↑t)≠run y t (118-↑t) ↔ t≤44 ∨ q=true) := by
  dsimp only
  refine ⟨?_,precise q t⟩
  rw [copy,copy]
  exact (show ∀q : Bool,(false ^^ q)≠(true ^^ q) by decide) _

theorem unlimited (q r : Bool) :
    Bridge.Bank.Trio.chain (pins q r) 0 empty q :=
  Bridge.Bank.Trio.origin (lower q r)

end Rule30.WriteChain.Bank.Window
