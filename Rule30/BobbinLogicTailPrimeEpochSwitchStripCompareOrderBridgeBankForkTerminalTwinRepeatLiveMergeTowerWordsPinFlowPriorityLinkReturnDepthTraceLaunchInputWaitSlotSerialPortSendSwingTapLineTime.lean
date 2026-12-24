import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineChoice

/-! The permanent fourth bit on the western front leaves
time for the comparison and the XOR before the next launch. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line
open Carrier (ray)

variable {z : Row} (h : Seed z)
include h

theorem same : reference z=z := by
  funext j
  rw [reference]
  split
  · exact (h.blank j (by unfold atDepth;omega)).symm
  rfl

theorem west (t : Nat) : ray z t (-48)=true := by
  have g := anchor z t
  rwa [same h,h.one] at g

theorem nextWest (t : Nat) : ray z (t+1) (-47)=true := by
  have g := expected z (t+1) (by omega)
  rwa [same h,expect,h.one,Bool.true_or] at g

theorem low (t : Nat) : ray z (t+2) (-46)=false := by
  rw [Carrier.advance,show (-46:Int)-2= -48 by decide,show (-46:Int)-1= -47 by decide,
    west h,nextWest h]
  rfl

theorem phase (t : Nat) : ray z (t+3) (-45)=(!ray z (t+2) (-45)) := by
  rw [Carrier.advance,show (-45:Int)-2= -47 by decide,show (-45:Int)-1= -46 by decide,
    nextWest h,low h]
  simp [localRule]

theorem permanent (t : Nat) : ray z (t+4) (-44)=true := by
  have m (u : Nat) : ray z (u+3) (-44)=(ray z (u+2) (-45) || ray z (u+2) (-44)) := by
    rw [Carrier.advance,show (-44:Int)-2= -46 by decide,show (-44:Int)-1= -45 by decide,
      low h]
    simp [localRule]
  rw [m (t+1),m t,phase h]
  cases ray z (t+2) (-45) <;> simp

theorem early (i : Nat) : lag (depth z i)+2≤block i := by
  have l : 4≤block i := by
    have q : 0<2^i := Nat.pow_pos (by decide)
    unfold block stride period;omega
  have g : Bridge.east z (block i) (atDepth (22+(2*block i-4)))=true := by
    rw [Bridge.east,Order.shift,
      show 2*↑(block i)+atDepth (22+(2*block i-4))= -44 by unfold atDepth;omega]
    have f := permanent h (block i-4)
    rwa [Nat.sub_add_cancel l] at f
  have u : depth z i≤2*block i-4 := by
    by_cases q : depth z i≤2*block i-4
    · exact q
    rw [(bound h.active h.blank i).2.clear _ (by omega) (by omega)] at g
    contradiction
  unfold lag;omega

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line
