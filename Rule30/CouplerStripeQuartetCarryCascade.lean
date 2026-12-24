import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankRelayCascade
import Rule30.CouplerStripeQuartetCarryIdentify
import Rule30.CouplerStripeQuartetCarryEffect

/-! A single input change forces a recurring split at ray 126
after loading ray 30. The intervening ray 118 can start with
unrelated values on the two trajectories. -/
namespace Rule30.WriteChain.Quartet
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray)
open Strip.Head.Train.Compare.Order.Bridge.Bank (installed span tap lower persist)
open Strip.Head.Train.Compare.Order.Bridge.Bank.Shield (secondRank)
open Strip.Head.Train.Compare.Order.Bridge.Bank.Relay (restart)

variable {x y : Row} {s : Nat} {w : Nat → Bool} {q : Bool}

theorem mismatch (x y z : Bool) (a : (x ^^ y)=(z ^^ !z)) (d : x=y) : False := by
  rw [d,Bool.xor_self] at a
  cases z <;> contradiction

theorem afterLoad (h : installed x s 0 w q) (g : installed y s 0 w (!q)) :
    ∀u:Nat,1641≤u →
    Responds (reg x 118 (s+u)) (reg y 118 (s+u)) 288 16 := by
  intro u l
  have f := restart h (u:=s+u) (by omega)
  have p := restart g (u:=s+u) (by omega)
  have a := persist h g u
  have u := separateInputs f p (by
    intro same
    have d := (lower f 0 (by decide)).trans
      ((same.2 0 (by decide)).trans (lower p 0 (by decide)).symm)
    exact mismatch _ _ q a d)
  rw [secondRank] at u
  exact u

theorem recurrent (h : installed x s 0 w q) (g : installed y s 0 w (!q))
    (t : Nat) (l : s+1929≤t) :
    ∃i,t≤i ∧ i<t+16 ∧ Split x y 118 118 i i ∧
      (Retains x 118 (i+1) ↔ ¬Retains y 118 (i+1)) := by
  obtain ⟨j,a,b,c⟩ := (afterLoad h g 1641 (by decide)).writes (t-(s+1641)) (by omega)
  exact ⟨s+1641+j,by omega,by omega,c,c.choose.1⟩

open Strip.Head.Train.Compare.Order.Bridge
open Strip.Head.Train.Compare.Order.Bridge.Bank (deepRow recovered)

theorem fromPin (d : Nat) (w : Nat → Bool) (u : Nat)
    (l : (Deep.path Deep.origin d).time+1929≤u) :
    let x := deepRow d 0 w false
    let y := deepRow d 0 w true
    ∃i,u≤i ∧ i<u+16 ∧ Split x y 118 118 i i ∧
      (Retains x 118 (i+1) ↔ ¬Retains y 118 (i+1)) :=
  recurrent (recovered d 0 w false) (recovered d 0 w true) u l

end Rule30.WriteChain.Quartet
