import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingRow

/-! At offset 362 the launched bit is back. Six other
cells recognize the usable packets without inspecting it. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing
open Plan.Packed (ones ones_bit)

def wires :=
  0x333333333333333300000000000000000f0f0f0f0f0f0f0fffffffffffffffffff00ff00ff00ff00c0f0c0f0c0f0c0f0300fcff0300fcff0595a966a595a966a177a422f177a422f5820e99ff28a43355bf3fcc78cac839ad70d61db4bf7adef

set_option maxHeartbeats 2500000 in
theorem check : weave first 362 &&& ones (64*12)=wires := by decide +kernel

def data (x : Bool) (m d : Nat) := wires.testBit (64*(19-d)+lane x m)

def signal (m : Nat) := decide (m%2=0)

def matchWord (w : Nat → Bool) :=
  !w 12 && (w 19 == w 16) && (w 18 != w 17) && (w 18 == w 15)

set_option maxHeartbeats 2000000 in
theorem flags : ∀x : Bool,∀m : Fin 32,
    first.testBit (64*11+lane x m.val)=signal m.val ∧
    data x m.val 8=signal m.val ∧
    matchWord (data x m.val)=decide (m.val<2) := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem gate : ∀x : Bool,∀m : Fin 2,∀j : Fin 12,
    data x m.val (8+j.val)=
      Marker.prepare (signal m.val) [(x,true)] j.val := by decide +kernel

variable {z : Row} {x : Bool}

theorem delayed (h : Loaded z x) (m d : Nat) (l : 8≤d) (u : d≤19) :
    Use.cell (entry z (2*m)) 362 d=data x m d := by
  have e : lane x m<64 := by unfold lane;cases x <;> simp <;> omega
  have q : 64*(19-d)+lane x m<64*12 := by omega
  rw [read h _ _ _ u,data,←check,Nat.testBit_and,ones_bit,decide_eq_true q,Bool.and_true]

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing
