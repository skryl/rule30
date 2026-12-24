import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingNorRotation

/-! Recover individual physical bits of a reference orbit
at every even epoch and arbitrary offsets from it. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Nor
open Use (cell)
open Plan.Packed (ones ones_bit)

theorem states (m : Nat) :
    ∃a : Nat,Frame (entry source (2*m)) (-48) a ∧ LaneAt (m%128) start a := by
  induction m with
  | zero =>
    rw [entry,epoch,Nat.mul_zero,Bridge.zero]
    exact ⟨seedBits,Return.load _ _ _,initialLane⟩
  | succ m ih =>
    obtain ⟨a,b,c⟩ := ih
    have q := project c 16384
    rw [check] at q
    rw [Nat.mul_succ,←Orbit.sum]
    refine ⟨_,flow b 16384,fun i => ?_⟩
    rw [←rotate]
    exact q i

def wire (a m d : Nat) := a.testBit (128*(22-d)+m%128)

theorem read (m t d : Nat) (l : d≤22) :
    cell (entry source (2*m)) t d=wire (roll start t) m d := by
  obtain ⟨a,b,c⟩ := states m
  rw [cell,show atDepth d= -48+↑(22-d:Nat) by unfold atDepth;omega]
  exact ((flow b t) _).trans (project c t _).symm

def strip (t : Nat) := roll start t &&& ones (128*7)

theorem narrow (m t d : Nat) (l : 16≤d) (u : d≤22) :
    cell (entry source (2*m)) t d=wire (strip t) m d := by
  rw [read _ _ _ u,wire,wire,strip,Nat.testBit_and,ones_bit,
    decide_eq_true (show 128*(22-d)+m%128<128*7 by omega),Bool.and_true]

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Nor
