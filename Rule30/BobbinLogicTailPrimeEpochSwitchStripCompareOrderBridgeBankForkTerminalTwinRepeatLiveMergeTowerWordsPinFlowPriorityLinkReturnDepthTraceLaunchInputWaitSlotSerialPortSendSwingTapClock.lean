import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapMachine

/-! A local synchronizer on the moving edge. No prior
epoch number, division or history is an input to the test. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap

def Clock (z : Row) (t : Nat) :=
  ∀i : Nat,i<58 → Bridge.east z t (-45+↑i)=key.testBit i

theorem width (i : Nat) (l : 58≤i) : key.testBit i=false :=
  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide +kernel : key<2^58)
    (Nat.pow_le_pow_right (by decide) l))

variable {z : Row} {t : Nat} (h : Active z)
include h

theorem right (t : Nat) (i : Nat) (l : 58≤i) :
    Bridge.east z t (-45+↑i)=false := by
  induction t generalizing i with
  | zero => rw [Bridge.zero,h i,width i l]
  | succ t ih =>
    rw [Bridge.stepEast,show -45+↑i+1= -45+↑(i+1:Nat) by omega,
      show -45+↑i+2= -45+↑(i+2:Nat) by omega,ih _ l,ih _ (by omega),ih _ (by omega)]
    rfl

theorem header : Clock z t ↔ Active (Bridge.east z t) := by
  refine ⟨?_,fun g i _ => g i⟩
  intro g i
  by_cases l : i<58
  · exact g i l
  rw [right h t i (by omega),width i (by omega)]

theorem timing : Clock z t ↔ ∃n : Nat,t=period*n := by
  rw [header h]
  refine ⟨?_,?_⟩
  · intro e
    by_cases f : t=0
    · exact ⟨0,by omega⟩
    obtain ⟨i,m,g⟩ := Launch.factor t (by omega)
    by_cases a : 19≤i
    · refine ⟨2^(i-19)*(2*m+1),?_⟩
      rw [g,show period=2^19 by decide,←Nat.mul_assoc,←Nat.pow_add,
        Nat.add_sub_of_le a]
    have q := scale (Depth.twice (x:=z) (p:=t) (agree e h)) (2^(18-i))
    have u : (t+t)*2^(18-i)=period*(2*m+1) := by
      rw [←Nat.mul_two,g,show period=2^19 by decide]
      have p : 2^19=2^i*2*2^(18-i) := by
        rw [←Nat.pow_succ,←Nat.pow_add,show i+1+(18-i)=19 by omega]
      rw [p];ac_rfl
    rw [u] at q
    have v : (!z (atDepth 20))=z (atDepth 20) :=
      (odd h m).symm.trans (q _ (by omega))
    exact False.elim ((show ∀b : Bool,(!b)≠b by decide) _ v)
  rintro ⟨n,rfl⟩
  exact valid h n

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap
