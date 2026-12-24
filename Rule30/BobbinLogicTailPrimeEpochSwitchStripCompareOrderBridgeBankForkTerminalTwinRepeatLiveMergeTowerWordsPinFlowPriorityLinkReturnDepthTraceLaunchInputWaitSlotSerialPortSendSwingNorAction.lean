import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingNorWords

/-! First W and K change, leaving B intact. Then the newly
available K controls B through a NOR with the local bit on
ray 19. All three data cells are retained until the next hit. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Nor

def firstStep (a : Bits) : Bits :=
  ⟨!a.r,a.w ^^ a.r,a.k ^^ !(a.r || a.w),a.b⟩

def secondStep (a : Bits) : Bits :=
  ⟨!a.r,a.w,a.k,a.b ^^ !(a.r || a.k)⟩

def restart (a : Bits) : Bits := {a with r:= !a.r}

def Verified (a b c d : Bits) := b=firstStep a ∧ c=secondStep b ∧ d=restart c

instance (a b c d : Bits) : Decidable (Verified a b c d) := by
  unfold Verified
  infer_instance

def Test (i j : Nat) (v : Bool) :=
  Verified (flip v (laneBits before i 16)) (flip v (laneBits middle i 19))
    (flip v (laneBits after i 16)) (flip v (laneBits before j 16))

instance (i j : Nat) (v : Bool) : Decidable (Test i j v) := by
  unfold Test
  infer_instance

set_option maxHeartbeats 6000000 in
theorem table : ∀p : Fin 4,∀v : Bool,
    Test (32*p.val) (32*p.val+1) v ∧
    Test (32*p.val+1) (32*(p.val+1)) v := by decide +kernel

theorem phaseEq {i j p q : Nat} (a : i%128=p%128) (b : j%128=q%128) (v : Bool) :
    Test i j v ↔ Test p q v := by
  simp only [Test,laneBits,group,wire,a,b]

theorem both (p : Nat) (v : Bool) :
    Test (32*p) (32*p+1) v ∧ Test (32*p+1) (32*(p+1)) v := by
  have h := table ⟨p%4,by omega⟩ v
  have a : (32*p)%128=(32*(p%4))%128 := by omega
  have b : (32*p+1)%128=(32*(p%4)+1)%128 := by omega
  have c : (32*(p+1))%128=(32*(p%4+1))%128 := by omega
  exact ⟨(phaseEq a b _).mpr h.1,(phaseEq b c _).mpr h.2⟩

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Nor
