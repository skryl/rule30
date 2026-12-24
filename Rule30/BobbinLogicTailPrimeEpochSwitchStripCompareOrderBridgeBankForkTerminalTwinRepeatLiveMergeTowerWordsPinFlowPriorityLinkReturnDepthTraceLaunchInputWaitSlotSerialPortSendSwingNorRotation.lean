import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingNor

namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Nor
set_option exponentiation.threshold 9000

def seedBits := Swing.initial false <<< 3

def source := Return.install (-48) seedBits (fun _ => false)

theorem loaded : Loaded source false := by
  intro i
  have f := Return.load (-48) seedBits (fun _ => false) (i+3)
  rw [show -48+↑(i+3:Nat)= -45+↑i by omega,seedBits,Nat.testBit_shiftLeft,
    decide_eq_true (show 3≤i+3 by omega),Bool.true_and,Nat.add_sub_cancel] at f
  exact f

set_option maxHeartbeats 2500000 in
theorem initialLane : LaneAt 0 start seedBits := by
  have f : ∀i : Fin 61,start.testBit (128*i.val+0)=seedBits.testBit i.val := by
    decide +kernel
  intro i
  by_cases a : i<61
  · exact f ⟨i,a⟩
  have b : seedBits<2^61 := by decide +kernel
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le fits.1
      (Nat.pow_le_pow_right (by decide) (by omega : 128*61≤128*i+0))),
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le b
      (Nat.pow_le_pow_right (by decide) (by omega : 61≤i)))]

set_option maxHeartbeats 100000000 in
theorem finite : ∀r : Fin 128,∀i : Fin 61,finish.testBit (128*i.val+r.val)=
    start.testBit (128*i.val+(r.val+1)%128) := by decide +kernel

theorem rotate (m i : Nat) :
    finish.testBit (128*i+m%128)=start.testBit (128*i+(m+1)%128) := by
  by_cases a : i<61
  · have g := finite ⟨m%128,by omega⟩ ⟨i,a⟩
    simp only [show (m%128+1)%128=(m+1)%128 by omega] at g
    exact g
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le fits.2
      (Nat.pow_le_pow_right (by decide) (by omega : 128*61≤128*i+m%128))),
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le fits.1
      (Nat.pow_le_pow_right (by decide) (by omega : 128*61≤128*i+(m+1)%128)))]

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Nor
