import Rule30.CouplerStripeBankWindowPair

/-! On the one permitted diagonal, the new value at the second rank is an XOR of both old bits and a common sign. Both guard pins are high. -/
namespace Rule30.WriteChain.Bank.Window
open Duplex (Bits)
open Carrier (Agree ray background)
open Strip.Head.Train.Compare.Order
open Strip.Head.Train.Compare.Order.Bridge.Bank (installed displacement target tap)
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

open Strip.Head.Train.Compare.Order.Bridge.Bank (get seed span phase)
open Strip.Head.Train.Compare.Order.Bridge.Bank.Relay (slot record empty)

variable {x : Row} {t : Nat} {q r : Bool}

def polarity (t : Nat) := !jump t false false

theorem low44 (h : pair x t q r) : get x t 0 44=(!q) := by
  have g := Bridge.Bank.Relay.ground (show installed x t 1 (slot empty 0 q) r from h)
  have f (j : Nat) : get x t 0 (j+4)=(!get x t 0 j) := Bridge.Bank.flips g j
  have p : get x t 0 0=q := g.2.1
  have e (i j : Nat) : get x t 0 (j+8*i)=get x t 0 j := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [show j+8*(i+1)=j+8*i+4+4 by omega,f,f,Bool.not_not,ih]
  rw [show 44=4+8*5 by decide,e,show 4=0+4 by decide,f 0,p]

theorem high44 (h : pair x t q r) : get x t 1 44=(r ^^ q ^^ polarity t) := by
  have g : installed x t 1 (slot empty 0 q) r := h
  have f (j : Nat) : get x t 1 (j+8)=(!get x t 1 j) := Bridge.Bank.flips g j
  rw [show 44=4+8+8+8+8+8 by decide,f 36,f 28,f 20,f 12,f 4,add h,polarity]
  exact (show ∀b c d : Bool,(!(!(!(!(!(b ^^ c ^^ d))))))=(b ^^ c ^^ !d) by decide) _ _ _

theorem both (h : pair x t q r) :
    installed x t 0 empty q ∧
    pair x (t+44) (!q) (r ^^ q ^^ polarity t) := by
  have f := after h 44
  rw [low44 h,high44 h] at f
  exact ⟨Bridge.Bank.Relay.ground h,f⟩

theorem continuous (h : pair x t q r) (i : Nat) :
    let u := t+i
    let a := ray x u 30
    let b := ray x u 118
    ray x (u+44) 30=(!a) ∧ ray x (u+44) 118=(b ^^ a ^^ polarity u) ∧
    ray x u 31=true ∧ ray x (u+44) 119=true := by
  have a := (both (after h i))
  have e := (Bridge.Bank.Relay.ground (show installed x (t+i+44) 1 _ _ from a.2)).2.1
  have f := a.2.2.1
  have g := a.1.2.2
  have z := a.2.2.2
  unfold Bridge.Bank.get at *
  rw [Bridge.Bank.Shield.firstRank] at e g
  rw [Bridge.Bank.Shield.firstRank,Bridge.Bank.Shield.secondRank] at f
  rw [Bridge.Bank.Shield.secondRank] at z
  exact ⟨e,f,g,z⟩

end Rule30.WriteChain.Bank.Window
