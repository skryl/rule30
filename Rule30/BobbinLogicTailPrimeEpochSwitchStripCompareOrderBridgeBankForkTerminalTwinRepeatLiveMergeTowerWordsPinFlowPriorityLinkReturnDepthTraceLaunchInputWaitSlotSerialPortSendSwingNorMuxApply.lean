import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingNorMuxMasks

/-! The value at the common write time t+8580 reappears
as the fourth operand at the next hit, for every hit and
every choice of further storage. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Nor.Mux

def Write (z : Row) (t s : Nat) :=
  written z t=(old z t ^^ guard (initialState z t)) ∧ old z s=written z t

variable {z : Row} {t s : Nat} (h : Loaded z false)
include h

theorem interval (m k : Nat) :
    base z (m+k)=(net (change z) (32*phase z+m) k ^^ base z m) := by
  induction k with
  | zero => rw [Nat.add_zero,net,Bool.false_xor]
  | succ k ih =>
    rw [←Nat.add_assoc,update h,←Nat.add_assoc,ih,net,Bool.xor_assoc]

theorem applyAt {m k : Nat} (g : Test (change z) (32*phase z+m) k) :
    Write z (instant m) (instant (m+k)) := by
  obtain ⟨a,b⟩ := g
  rw [Write,action h,operand h,begins h,operand h,interval h,←Nat.add_assoc]
  constructor
  · rw [a]
    exact (show ∀x y v : Bool,((x ^^ v) ^^ y)=((x ^^ y) ^^ v) by decide) _ _ _
  rw [←Bool.xor_assoc,b]

theorem write (a : NextHit z t s) : Write z t s := by
  obtain ⟨n,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := identify h a
  · apply applyAt (m:=32*n) (k:=1) h
    rw [←Nat.mul_add]
    exact (table _ _).1
  rw [off,on,show 32*(n+1)=32*n+1+31 by omega]
  apply applyAt h
  rw [←Nat.add_assoc,←Nat.mul_add]
  exact (table _ _).2

theorem separated (a : NextHit z t s) : t+8580<s := by
  obtain ⟨n,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := identify h a <;> unfold on off instant <;> omega

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Nor.Mux
