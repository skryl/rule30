import Rule30.CouplerStripeBankClockChart

/-! The three literal current bits determine both the next tick and the next four-tick state. The complete phase table is checked on the existing 32-tick profile. -/
namespace Rule30.WriteChain.Bank.ClockLoad
open Carrier (Agree ray background)
open Strip.Head.Train.Compare.Order.Bridge.Bank
open Degree (Word Table atWord observe block)
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

open Grid.Revisit.Majority.Higher.Shift.Store

abbrev Three := Bool × Bool × Bool

def digits (x : Row) : Three := (x 30,x 118,x 214124)

def tick (p : Nat) (v : Three) : Three :=
  let (a,b,e) := v
  let middle := if p=0 then !a else if p=2 then true else a
  let upper := if p=0 then a else if p=1 then a ^^ b else if p=2 then b else a && !b
  (a ^^ decide (p=3),b ^^ middle,e ^^ upper)

def stride (p : Nat) (v : Three) : Three :=
  let (a,b,e) := v
  (!a,b ^^ (if p=1 then !a else a),e ^^ (if p=0 then a && b else !(a && b)))

def law (p : Nat) (x : Row) :=
  digits (ray x 1)=tick p (digits x) ∧ digits (ray x 4)=stride p (digits x)

def three (t : Nat) : Three :=
  let u := Grid.Revisit.Majority.Higher.Shift.Store.Chart.packed t
  (u.testBit 29,u.testBit 117,u.testBit 214123)

theorem enumeration : ∀t : Fin 32,
    three (t.val+1)=tick (t.val%4) (three t.val) ∧
    three (t.val+4)=stride (t.val%4) (three t.val) := by decide +kernel

end Rule30.WriteChain.Bank.ClockLoad
