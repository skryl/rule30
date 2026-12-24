import Rule30.CouplerStripeBankLinkClock

/-! A shorter checked instance with two useful instructions and an output copy. Either order of the remote counts uses one and the same clock schedule. -/
namespace Rule30.WriteChain.Bank.Link
open Duplex (Bits)
open Rule30.Coupler
open Coupler.Stripe (ray Tail)
open Pin (compute span elapsed tape)
open Strip.Head.Train.Compare.Order
open Strip.Head.Train.Compare.Order.Bridge (line site)
open Strip.Head.Train.Compare.Order.Bridge.Bank (installed displacement target tap)
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

def flip : Bits := (true,true)

set_option maxHeartbeats 5000000 in
theorem pattern :
    Weft.literal (tape Pin.one (code [flip])) (span (code [flip]))=0x6000000076 :=
  by decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 40000 in
theorem compact : schedule Pin.one [flip] 13 := by
  apply Weft.compact (by decide)
  rw [pattern]
  decide +kernel

theorem negate (a b : Nat) (w : Nat → Bool) (k : Nat) :
    let t := 49152*(min a b+1)+18
    let x := machine Pin.one [flip] 13 a b 0 w
    let s := Bridge.Bank.Shield.visit t 0 w k
    let z := (!test a b) ^^ Bridge.Bank.Shield.decision t 0 w
    t+1632+8*k≤s ∧ s<t+1640+8*k ∧
      Carrier.ray x s 117=false ∧ Carrier.ray x s 116=z ∧
      Carrier.ray x (s+1) 118=(Carrier.ray x s 118 ^^ z) ∧
      Carrier.ray x (s+8) 118=(!Carrier.ray x s 118) := by
  have g := firstClock compact a b w k
  have e (q : Bool) : answer Pin.one [flip] q=(!q) := by cases q <;> decide +kernel
  rw [e] at g
  exact g

end Rule30.WriteChain.Bank.Link
