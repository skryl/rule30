import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendTapeRepeat

/-! A finite stream of independent zero tests. Each result
controls an XOR into a literal destination, whose new value
enables or disables the following test. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Tape
open Marker (Op)

abbrev Record := List Bool × Bool

def test (u : List Bool) : List Op := u.map fun x => (x,false)

def zero (u : List Bool) : Bool := u.all fun x => !x

def block (r : Record) : List Op := test r.1++[(false,r.2)]

def encode (rs : List Record) : List Op := rs.flatMap block

def action (c : Bool) (r : Record) : Bool := r.2 ^^ (c && zero r.1)

def process (c : Bool) (rs : List Record) : Bool := rs.foldl action c

theorem exactZero (u : List Bool) : zero u=true ↔ ∀x∈u,x=false := by
  simp [zero]

theorem testLength (u : List Bool) : (test u).length=u.length := by
  simp [test]

theorem join (c : Bool) (xs ys : List Op) :
    Marker.compute c (xs++ys)=Marker.compute (Marker.compute c xs) ys := by
  simp only [Marker.compute,List.foldl_append]

theorem detect (c : Bool) (u : List Bool) : Marker.compute c (test u)=(c && zero u) := by
  induction u generalizing c with
  | nil => cases c <;> rfl
  | cons b u ih =>
    change Marker.compute (Marker.gate c b false) (test u)=(c && (!b && zero u))
    rw [ih,Marker.gate]
    simp only [Bool.false_xor,Bool.and_assoc]

theorem applyBlock (c : Bool) (r : Record) : Marker.compute c (block r)=action c r := by
  rw [block,join,detect]
  change Marker.gate _ _ _=_
  simp [Marker.gate,action]

theorem compile (c : Bool) (rs : List Record) :
    Marker.compute c (encode rs)=process c rs := by
  induction rs generalizing c with
  | nil => rfl
  | cons r rs ih =>
    change Marker.compute c (block r++encode rs)=process (action c r) rs
    rw [join,applyBlock,ih]

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Tape
