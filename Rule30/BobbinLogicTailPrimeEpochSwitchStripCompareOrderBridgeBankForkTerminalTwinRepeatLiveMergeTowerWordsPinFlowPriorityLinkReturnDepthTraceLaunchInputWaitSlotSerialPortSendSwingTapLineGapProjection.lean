import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineGapPulse

/-! Link the packed lane check to the literal controller.
All lanes after the first are certified by the preceding one. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line.Gap

def source := blank false false true

def raw : Nat := 0x1d3784d90e5d639900

theorem prepared : Seed source := setup false false

theorem initialFrame : Frame source (-56) raw := by
  have p : ∀i : Fin 69,source (-56+↑i.val)=raw.testBit i.val := by decide +kernel
  intro i
  by_cases q : i<69
  · exact p ⟨i,q⟩
  have f := prepared.active (i-11)
  rw [show -45+↑(i-11:Nat)= -56+↑i by omega,width _ (by omega)] at f
  rw [f,Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide +kernel : raw<2^69)
    (Nat.pow_le_pow_right (by decide) (by omega : 69≤i)))]

set_option exponentiation.threshold 80000
set_option maxHeartbeats 5000000 in
theorem initialLane : lane 0 matrix raw := by
  have p : ∀i : Fin 69,matrix.testBit (1024*i.val+0)=raw.testBit i.val := by decide +kernel
  intro i
  by_cases q : i<69
  · exact p ⟨i,q⟩
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide +kernel : matrix<2^70656)
      (Nat.pow_le_pow_right (by decide) (by omega : 70656≤1024*i+0))),
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide +kernel : raw<2^69)
      (Nat.pow_le_pow_right (by decide) (by omega : 69≤i)))]

theorem history (m : Nat) (l : m<1024) :
    ∃a : Nat,Frame (Bridge.east source (16384*m)) (-56) a ∧ lane m matrix a := by
  induction m with
  | zero =>
    rw [Nat.mul_zero,Bridge.zero]
    exact ⟨raw,initialFrame,initialLane⟩
  | succ m ih =>
    obtain ⟨a,g,p⟩ := ih (by omega)
    have q := project p 16384
    rw [checked] at q
    rw [Nat.mul_succ,←Bridge.add]
    exact ⟨_,flow g 16384,fun i => (link m i l).symm.trans (q i)⟩

theorem bit (m i : Nat) (l : m<1024) :
    Bridge.east source (16384*m) (-56+↑i)=matrix.testBit (1024*i+m) := by
  obtain ⟨_,g,p⟩ := history m l
  exact (g i).trans (p i).symm

theorem last (i : Nat) :
    Bridge.east source 16777216 (-56+↑i)=finish.testBit (1024*i+1023) := by
  obtain ⟨_,g,p⟩ := history 1023 (by decide)
  have q := project p 16384
  rw [checked] at q
  have f := flow g 16384
  rw [Bridge.add] at f
  exact (f i).trans (q i).symm

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line.Gap
