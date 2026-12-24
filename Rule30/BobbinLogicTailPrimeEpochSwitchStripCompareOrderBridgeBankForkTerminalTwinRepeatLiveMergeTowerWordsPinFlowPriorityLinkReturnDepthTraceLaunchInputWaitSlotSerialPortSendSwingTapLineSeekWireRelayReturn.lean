import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineSeekWireRelayLoad

/-! On one physical orbit, the same finite input recurs at
positive times. The intervening selector read is then the actual
control at the distant gate and at the packet inlet. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line.Seek.Wire.Relay

def cycle (h m : Nat) := deep h+10+4*m

def visit (z : Row) (h m n : Nat) := returns z (cycle h m) n

def Common (h m : Nat) (r z : Row) := Match r z (atDepth (23+(3+cycle h m)))

variable {z r : Row} {h m : Nat} {e x y c a : Bool} {p : Port.Pipe.Program}

theorem prior (g : Active z) (h m n : Nat) : Common h m (visit z h m n) z :=
  again g _ _

variable (f : Common h m r z)
include f

theorem given (s : Wire.Given z (rank h) e x y false c) :
    Wire.Given r (rank h) e x y false c := by
  apply Wire.keep s
  exact fun i l => f _ (by unfold cycle deep atDepth at *;omega)

theorem complete (s : Wire.Given z (rank h) e x y false c) (q : Ready z h e x y c a) :
    Ready r h e x y c a := by
  refine ⟨(given f s).1,?_⟩
  intro i
  rw [←q.frame,shadow,shadow,low,low,Use.Range.setBit,Use.Range.setBit,
    f _ (by unfold place start cycle atDepth;omega)]

theorem memory (s : Port.Pipe.Stores z 0 (place h) p m) :
    Port.Pipe.Stores r 0 (place h) p m := by
  have g : Port.Pipe.Same (Port.Pipe.tape r 0 (place h))
      (Port.Pipe.tape z 0 (place h)) (4*m) := by
    intro i l
    rw [Port.Pipe.tape,Port.Pipe.tape,Use.cell,Use.cell,Bridge.zero,Bridge.zero]
    exact f _ (by unfold place start cycle atDepth;omega)
  exact fun i l => ((Port.Pipe.length m).mp g i l).trans (s i l)

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line.Seek.Wire.Relay
