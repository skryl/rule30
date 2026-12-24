import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendTape

/-! Install an independent literal list. The preceding
control v and old target b are separate choices. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Tape
open Marker (Op)

def word (b : Bool) (xs : List Op) : Marker.Tape := fun j =>
  if j<Marker.width xs.length then Marker.prepare b xs j else false

def row (i p : Nat) (v b : Bool) (xs : List Op) := board i p v (word b xs)

def fuel (xs : List Op) := Marker.width xs.length - 1

theorem fits (xs : List Op) : Marker.width xs.length=fuel xs + 1 := by
  have e := Marker.room xs.length
  unfold fuel
  omega

theorem cut (b : Bool) (xs : List Op) (j : Nat) (a : j≤fuel xs) :
    word b xs j=Marker.prepare b xs j := by
  rw [word,if_pos (by rw [fits];omega)]

theorem lead (b : Bool) (xs : List Op) : word b xs 0=b := by
  rw [cut _ _ _ (by omega)]
  exact (Marker.start b xs).1

theorem finite (i p : Nat) (v b : Bool) (xs : List Op) : Ends (row i p v b xs) := by
  apply Send.finite (n:=fuel xs)
  intro j u
  rw [word,if_neg (by rw [fits];omega)]

theorem pin (i p : Nat) (b : Bool) (xs : List Op) (j : Int) (a : j≠atDepth (port i)) :
    row i p false b xs j=row i p true b xs j := only _ _ _ _ a

theorem data (i p : Nat) (v b : Bool) (xs : List Op) (j : Nat)
    (l : 0<j) (u : j≤fuel xs) :
    row i p v b xs (atDepth (target i p+j))=Marker.prepare b xs j := by
  rw [row,board,if_neg (by unfold atDepth target;omega),if_pos (by unfold atDepth;omega)]
  rw [show (atDepth (target i p)-atDepth (target i p+j)).toNat=j by unfold atDepth;omega]
  exact cut _ _ _ u

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Tape
