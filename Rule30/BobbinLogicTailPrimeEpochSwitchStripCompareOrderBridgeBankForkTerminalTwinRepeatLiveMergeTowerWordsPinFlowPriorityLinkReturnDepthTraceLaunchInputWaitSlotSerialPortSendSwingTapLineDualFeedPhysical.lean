import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineDualFeedSupply

/-! At every two-tick step, all eight physical bits of the
supply are in place. The next write uses the old answer and
the comparison packet, then passes the result farther west. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line.Dual.Feed
open Use (cell)
open Carrier (ray)

def answer (z : Row) (i : Nat) := Port.Pipe.carry z 6 42 i

def memory (z : Row) (i : Nat) := Port.Pipe.memory z 6 42 i

variable (u e x y : Bool)

theorem frame (i j : Nat) :
    ray (board u e x y) (6+2*i) (-56-j)=(state (out e x y i) x y).testBit j := by
  rw [←history]
  generalize 6+2*i=t
  induction t generalizing j with
  | zero => exact rawAt _ _ _ _ _
  | succ t ih =>
    rw [Carrier.advance,Seek.Wire.advance,Seek.Wire.step,
      Nat.testBit_xor,Nat.testBit_or,Nat.testBit_shiftRight,Nat.testBit_shiftRight,
      show (-56:Int)-j-2= -56-↑(j+2:Nat) by omega,
      show (-56:Int)-j-1= -56-↑(j+1:Nat) by omega,ih,ih,ih]
    simp only [localRule,Nat.add_comm]

theorem value (i : Nat) : answer (board u e x y) i=out e x y i := by
  rw [answer,Port.Pipe.carry,Use.Range.diagonal,
    show atDepth (42+4*i)+2*↑(6+2*i:Nat)= -56-↑(0:Nat) by unfold atDepth;omega,
    frame,low]

theorem supply (i : Nat) : memory (board u e x y) i=fuel x y := by
  funext j
  rw [memory,Port.Pipe.memory,Port.Pipe.tape,Use.Range.diagonal,
    show atDepth (42+4*i+j+1)+2*↑(6+2*i:Nat)= -56-↑(j+1:Nat) by unfold atDepth;omega,
    frame,upper]

theorem step (i : Nat) :
    Port.Pipe.head (memory (board u e x y) i) 0=packet x y ∧
    answer (board u e x y) (i+1)=Port.Pipe.apply (answer (board u e x y) i) (packet x y) ∧
    answer (board u e x y) (i+1)=(y && !answer (board u e x y) i) := by
  have g : Port.Pipe.head (memory (board u e x y) i) 0=packet x y := by rw [supply,first]
  have r := (Port.Pipe.update (board u e x y) 6 42 i).2
  rw [memory] at g
  rw [g] at r
  refine ⟨g,r,?_⟩
  rw [answer,r,gate]
  rfl

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line.Dual.Feed
