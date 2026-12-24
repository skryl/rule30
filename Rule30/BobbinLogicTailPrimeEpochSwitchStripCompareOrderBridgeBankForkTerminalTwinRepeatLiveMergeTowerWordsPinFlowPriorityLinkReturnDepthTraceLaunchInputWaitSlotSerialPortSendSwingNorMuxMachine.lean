import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingNorMuxSetup

/-! All four bits participate on each pair of visits.
They are literal simultaneous cells at the read time. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Nor.Mux

structure Register where
  a : Bits
  c : Bool
deriving DecidableEq

def atHit (z : Row) (t : Nat) : Register := ⟨initialState z t,old z t⟩

def execute (r : Register) : Register :=
  ⟨Nor.twice r.a,r.c ^^ !pick r.a⟩

def start (w k b c : Bool) : Register := ⟨⟨false,w,k,b⟩,c⟩

def iterate (r : Register) : Nat → Register
  | 0 => r
  | n+1 => execute (iterate r n)

theorem beginAt (w k b c : Bool) :
    atHit (preset w k b c) (on 0)=start w k b c := by
  rw [atHit,show on 0=362 by rfl,high,initial]
  rfl

theorem program {z : Row} (h : Loaded z false) (n : Nat) :
    atHit z (on (n+1))=execute (atHit z (on n)) := by
  obtain ⟨a,b,c⟩ := picks h n
  simp only [atHit,execute,b,a,c]

theorem run (w k b c : Bool) (n : Nat) :
    atHit (preset w k b c) (on n)=iterate (start w k b c) n := by
  induction n with
  | zero => exact beginAt w k b c
  | succ n ih => rw [program (prepare w k b c),ih,iterate]

theorem visible (w k b c : Bool) :
    let z := preset w k b c
    written z (off 0)=(c ^^ !(if w then k else b)) ∧
    old z (on 1)=written z (off 0) := by
  obtain ⟨a,d,_⟩ := picks (prepare w k b c) 0
  rw [show on 0=362 by rfl,high,initial] at a
  exact ⟨a,d⟩

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Nor.Mux
