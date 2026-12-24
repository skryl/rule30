import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingNorMuxTrace

/-! The two phases impose different writes. In the first
the toggle is W OR B. In the second it is (NOT W) OR K.
The same checkpoints work in both phases. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Nor.Mux

def guard (a : Bits) := if a.r then (!a.w || a.k) else (a.w || a.b)

def net (v : Bool) (i : Nat) : Nat → Bool
  | 0 => false
  | k+1 => bit (delta v) (i+k) ^^ net v i k

def Test (v : Bool) (i k : Nat) :=
  let u := bit (readAt v) i
  let a := flip v (laneBits before i 16)
  let r := bit (writeAt v) i
  r=(u ^^ guard a) ∧ (bit (readAt v) (i+k) ^^ net v i k)=r

instance (v : Bool) (i k : Nat) : Decidable (Test v i k) := by
  unfold Test
  infer_instance

set_option maxHeartbeats 6000000 in
theorem finite : ∀p : Fin 4,∀v : Bool,
    Test v (32*p.val) 1 ∧ Test v (32*p.val+1) 31 := by decide +kernel

theorem congruence (v : Bool) {i j : Nat} (e : i%128=j%128) (k : Nat) :
    net v i k=net v j k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [net,net,ih,bit,bit,show (i+k)%128=(j+k)%128 by omega]

theorem sameTest (v : Bool) {i j : Nat} (e : i%128=j%128) (k : Nat) :
    Test v i k ↔ Test v j k := by
  simp only [Test,bit,laneBits,group,wire,e,congruence v e,
    show (i+k)%128=(j+k)%128 by omega]

theorem table (p : Nat) (v : Bool) :
    Test v (32*p) 1 ∧ Test v (32*p+1) 31 := by
  have h := finite ⟨p%4,by omega⟩ v
  have a : (32*p)%128=(32*(p%4))%128 := by omega
  have b : (32*p+1)%128=(32*(p%4)+1)%128 := by omega
  exact ⟨(sameTest v a _).mpr h.1,(sameTest v b _).mpr h.2⟩

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Nor.Mux
