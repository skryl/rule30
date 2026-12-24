import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineDual

/-! Project the packed comparison onto the ordinary orbit
with the high pin. Only the two lowest columns are needed
at the midpoint and at the end. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line.Dual
set_option exponentiation.threshold 80000

theorem frame : Frame Gap.high (-56) raw := by
  have g : ∀i : Fin 69,Gap.high (-56+↑i.val)=raw.testBit i.val := by decide +kernel
  intro i
  by_cases l : i<69
  · exact g ⟨i,l⟩
  rw [Gap.single _ (by omega),Gap.initialFrame i,
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide +kernel : Gap.raw<2^69)
      (Nat.pow_le_pow_right (by decide) (by omega : 69≤i))),
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide +kernel : raw<2^69)
      (Nat.pow_le_pow_right (by decide) (by omega : 69≤i)))]

set_option maxHeartbeats 5000000 in
theorem first : Gap.lane 0 matrix raw := by
  have g : ∀i : Fin 69,matrix.testBit (1024*i.val+0)=raw.testBit i.val := by decide +kernel
  intro i
  by_cases l : i<69
  · exact g ⟨i,l⟩
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide +kernel : matrix<2^70656)
      (Nat.pow_le_pow_right (by decide) (by omega : 70656≤1024*i+0))),
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide +kernel : raw<2^69)
      (Nat.pow_le_pow_right (by decide) (by omega : 69≤i)))]

theorem history (r : Nat) (l : r<1024) :
    ∃n : Nat,Frame (Bridge.east Gap.high (16384*r)) (-56) n ∧ Gap.lane r matrix n := by
  induction r with
  | zero =>
    rw [Nat.mul_zero,Bridge.zero]
    exact ⟨raw,frame,first⟩
  | succ r ih =>
    obtain ⟨n,f,g⟩ := ih (by omega)
    have next := Gap.project g 16384
    rw [checked] at next
    rw [Nat.mul_succ,←Bridge.add]
    exact ⟨_,flow f 16384,fun i => (link r i l).symm.trans (next i)⟩

theorem mid (i : Nat) :
    Bridge.east Gap.high 8388608 (-56+↑i)=matrix.testBit (1024*i+512) := by
  obtain ⟨_,f,g⟩ := history 512 (by decide)
  exact (f i).trans (g i).symm

theorem last (i : Nat) :
    Bridge.east Gap.high 16777216 (-56+↑i)=finish.testBit (1024*i+1023) := by
  obtain ⟨_,f,g⟩ := history 1023 (by decide)
  have p := Gap.project g 16384
  rw [checked] at p
  have a := flow f 16384
  rw [Bridge.add] at a
  exact (a i).trans (p i).symm

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line.Dual
