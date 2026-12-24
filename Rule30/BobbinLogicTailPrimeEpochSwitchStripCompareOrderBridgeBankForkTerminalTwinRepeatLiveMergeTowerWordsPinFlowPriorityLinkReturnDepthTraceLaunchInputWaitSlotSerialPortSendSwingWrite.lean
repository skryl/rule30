import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingOrbit

/-! On the next two ticks, the emitted value controls the
independent bit at depth 20. The changed bit is precisely
the value read at the following hit. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing
open Use (cell)

variable {z : Row} {x u : Bool} {t : Nat}

theorem toggle (g : Armed z t x u) :
    written z t=(old z t ^^ result z t) := by
  have a := changed g
  have v : Use.Carry.Has z (t+4) 16 false true true (old z t) :=
    ⟨a.2.1,a.2.2.1,a.2.2.2,rfl⟩
  have f := Port.operation v
  simp only [Use.Carry.gate,Bool.false_or,Bool.and_true,beq_self_eq_true] at f
  exact f

theorem front (h : Loaded z x) (n : Nat) : Armed z (on n) x true := by
  rw [on,←show signal (32*n)=true by unfold signal;simp;omega]
  exact active h (by omega)

theorem back (h : Loaded z x) (n : Nat) : Armed z (off n) x false := by
  rw [off,←show signal (32*n+1)=false by unfold signal;simp;omega]
  exact active h (by omega)

theorem firstResult (h : Loaded z x) (n : Nat) : result z (on n)=x :=
  (computes (front h n)).2

theorem secondResult (h : Loaded z x) (n : Nat) : result z (off n)=true := by
  simp [(computes (back h n)).2]

theorem toSecond (h : Loaded z x) (n : Nat) : written z (on n)=old z (off n) := by
  rw [toggle (front h n),firstResult h,firstValue h,secondValue h]
  cases x <;> cases raw z (32*n) <;> decide

theorem toFirst (h : Loaded z x) (n : Nat) : written z (off n)=old z (on (n+1)) := by
  rw [toggle (back h n),secondResult h,secondValue h,nextValue h]
  simp

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing
