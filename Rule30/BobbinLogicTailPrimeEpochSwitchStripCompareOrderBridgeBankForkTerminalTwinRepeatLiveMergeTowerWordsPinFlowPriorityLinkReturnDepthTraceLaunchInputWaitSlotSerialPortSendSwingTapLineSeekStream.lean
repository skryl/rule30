import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineSeekPulse

/-! A selected XOR drives the next packet and each revised
bit drives the following one. The launch packet code is
already the correct code when the controller reaches it. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line.Seek
open Use (cell)

def Armed (z : Row) (d : Nat) (p : Port.Pipe.Program) (m : Nat) :=
  Has z d ∧ z (-48)=true ∧ rate (4*m) ∣ delay d ∧ Port.Pipe.Stores z 0 (start d) p m

def Stage (z : Row) (d : Nat) (p : Port.Pipe.Program) (m n : Nat) :=
  let t := delay d
  let r := start d
  Port.Pipe.carry z t r n=Port.Pipe.run (target z d ^^ payload z d) p n ∧
  Port.Pipe.Same (Port.Pipe.memory z t r n) (Port.Pipe.finite (fun j => p (n+j)) (m-n)) (4*(m-n))

variable {z : Row} {d m n : Nat} {p : Port.Pipe.Program}

theorem same (g : Has z d) (w : rate m ∣ delay d) :
    Port.Pipe.Same (Port.Pipe.tape z (delay d) (start d)) (Port.Pipe.tape z 0 (start d)) m := by
  intro i l
  rw [Port.Pipe.tape,Port.Pipe.tape,restored g w _ (by omega) (by omega),cell,Bridge.zero]

variable (h : Armed z d p m)
include h

theorem prepared : Port.Pipe.Stores z (delay d) (start d) p m := by
  intro i l
  exact ((Port.Pipe.length m).mp (same h.1 h.2.2.1) i l).trans (h.2.2.2 i l)

theorem stage (l : n≤m) : Stage z d p m n := by
  have g := Port.Pipe.restAt (prepared h) l
  rw [Port.Pipe.Ready,answer h.1 h.2.1] at g
  exact g

theorem next (l : n<m) :
    let t := delay d
    let r := start d
    Port.Pipe.head (Port.Pipe.memory z t r n) 0=p n ∧
      Port.Pipe.carry z t r (n+1)=Port.Pipe.apply (Port.Pipe.carry z t r n) (p n) ∧ Stage z d p m (n+1) :=
  ⟨Port.Pipe.read (prepared h) l,(Port.Pipe.writes (prepared h) l).1,stage h (by omega)⟩

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line.Seek
