import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwing

/-! The even epochs on one orbit occupy every other lane.
At two-epoch intervals the active lane advances by two. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing
set_option exponentiation.threshold 4000

def lane (x : Bool) (m : Nat) := 2*(m%32)+x.toNat

def initial (x : Bool) := if x then 0x3e6981010180e92 else 0x3e6981010180e81

theorem extract {r u a : Nat} (g : u<2^(64*58)) (l : a<2^58)
    (b : ∀i : Fin 58,u.testBit (64*i.val+r)=a.testBit i.val) : Lane r u a := by
  intro i
  by_cases v : i<58
  · exact b ⟨i,v⟩
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le g
      (Nat.pow_le_pow_right (by decide) (by omega : 64*58≤64*i+r))),
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le l
      (Nat.pow_le_pow_right (by decide) (by omega : 58≤i)))]

set_option maxHeartbeats 10000000 in
theorem enters (x : Bool) : Lane (lane x 0) first (initial x) := by
  apply extract fits.1
  · cases x <;> decide +kernel
  cases x <;> decide +kernel

set_option maxHeartbeats 50000000 in
theorem finite : ∀ x : Bool,∀m : Fin 32,∀i : Fin 58,
    next.testBit (64*i.val+lane x m.val)=
      first.testBit (64*i.val+lane x (m.val+1)) := by decide +kernel

theorem rotate (x : Bool) (m i : Nat) :
    next.testBit (64*i+lane x m)=first.testBit (64*i+lane x (m+1)) := by
  by_cases a : i<58
  · have e := finite x ⟨m%32,by omega⟩ ⟨i,a⟩
    simp only [lane,Nat.mod_mod,show (m%32+1)%32=(m+1)%32 by omega] at e
    exact e
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le fits.2
      (Nat.pow_le_pow_right (by decide) (by omega : 64*58≤64*i+lane x m))),
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le fits.1
      (Nat.pow_le_pow_right (by decide) (by omega : 64*58≤64*i+lane x (m+1))))]

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing
