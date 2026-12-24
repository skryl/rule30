import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineDualSegmentPacked

/-! Eight packets encode a literal record and the common continuation of every unread stream. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line.Dual.Segment
open Port.Pipe (Packet)

def codeOf (p : Port.Pipe.Program) := Port.Pipe.compile (expand p)

def finite (p : Port.Pipe.Program) (m : Nat) := Port.Pipe.finite (expand p) (8*m)

def skip (p : Port.Pipe.Program) (n : Nat) : Port.Pipe.Program := fun j => p (n+j)

theorem shift (p : Port.Pipe.Program) (n i : Nat) :
    expand (skip p n) i=expand p (8*n+i) := by
  rw [expand,expand,skip,show (8*n+i)/8=n+i/8 by omega,
    show (8*n+i)%8=i%8 by omega]

theorem suffix (p : Port.Pipe.Program) (n : Nat) :
    Port.Pipe.tail (codeOf p) (8*n)=codeOf (skip p n) := by
  rw [codeOf,Port.Pipe.suffix,codeOf]
  exact congrArg Port.Pipe.compile (funext fun i => (shift p n i).symm)

theorem first (p : Port.Pipe.Program) :
    Port.Pipe.Same (codeOf p) (raw (p 0)) 32 := by
  apply (Port.Pipe.length 8).mpr
  intro i l
  rw [codeOf,Port.Pipe.compiled,packet _ _ l]
  exact (show expand p i=slot (p 0) i by simpa using slotAt p 0 i l)

theorem data (p : Port.Pipe.Program) :
    Port.Pipe.head (codeOf p) 0=idle ∧ Port.Pipe.head (codeOf p) 4=p 0 := by
  rw [Port.Pipe.aligned (first p) 0 (by decide),Port.Pipe.aligned (first p) 4 (by decide)]
  exact ⟨(literal _).1,(literal _).2.1⟩

theorem limit (p : Port.Pipe.Program) (m : Nat) :
    Port.Pipe.Same (finite p m) (codeOf p) (32*m) := by
  rw [show 32*m=4*(8*m) by omega]
  apply (Port.Pipe.length _).mpr
  intro i l
  rw [finite,codeOf,Port.Pipe.finiteCorrect _ _ _ l,Port.Pipe.compiled]

theorem outside (p : Port.Pipe.Program) (m i : Nat) (l : 32*m≤i) :
    finite p m i=false := by rw [finite,Port.Pipe.finite,if_neg (by omega)]

theorem readable (p : Port.Pipe.Program) (n : Nat) :
    Port.Pipe.head (Port.Pipe.tail (codeOf p) (8*n)) 4=p n := by
  rw [suffix,(data _).2,skip,Nat.add_zero]

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line.Dual.Segment
