import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingNorMuxLane

/-! Each mask describes the net change to the fourth
cell. We use the masks at the read and write checkpoints
and between consecutive even epochs. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Nor.Mux
open Use (cell)
open Plan.Packed (ones_bit)

def base (z : Row) (m : Nat) := entry z (2*m) (atDepth 23)

def old (z : Row) (t : Nat) := cell z (t+4) 23

def written (z : Row) (t : Nat) := cell z (t+8580) 23

def bit (a m : Nat) := a.testBit (m%128)

theorem same {u v : Row} {a : Nat} (f : Frame u (-48) a)
    (g : Frame v (-49) (a <<< 1)) : Match u v (atDepth 23) := by
  intro i l
  unfold atDepth at l
  have p := f (i+48).toNat
  have q := g ((i+48).toNat+1)
  rw [show -48+↑(i+48).toNat=i by omega] at p
  rw [show -49+↑((i+48).toNat+1:Nat)=i by omega,Nat.testBit_shiftLeft,
    decide_eq_true (show 1≤(i+48).toNat+1 by omega),Bool.true_and,Nat.add_sub_cancel] at q
  exact p.trans q.symm

variable {z : Row} (h : Loaded z false)
include h

theorem path (m t : Nat) :
    cell (entry z (2*m)) t 23=(bit (mask (change z) t) (32*phase z+m) ^^ base z m) := by
  obtain ⟨a,b,c⟩ := locate h m
  have p := Return.load (-49) (a <<< 1) (fun _ => false)
  have v := Return.here p
  rw [Nat.testBit_shiftLeft,decide_eq_false (by decide : ¬1≤0),Bool.false_and] at v
  have g := (Return.here (flow p t)).trans (project c t 0).symm
  rw [cell,edge (same b p),show atDepth 23= -49 by decide,g,v,Bool.xor_false,
    Nat.mul_zero,Nat.zero_add,bit,mask,Nat.testBit_and,ones_bit,
    decide_eq_true (show (32*phase z+m)%128<128 by omega),Bool.and_true]
  rfl

theorem update (m : Nat) :
    base z (m+1)=(bit (delta (change z)) (32*phase z+m) ^^ base z m) := by
  have g := path h m 16384
  rw [fullEq] at g
  rw [base,Nat.mul_succ,←Orbit.sum]
  exact g

theorem operand (m : Nat) :
    old z (instant m)=(bit (readAt (change z)) (32*phase z+m) ^^ base z m) := by
  have g := path h m 366
  rw [openEq,cell,entry,epoch,Bridge.add,←Nat.mul_assoc] at g
  rw [old,cell,instant,Nat.add_assoc]
  exact g

theorem action (m : Nat) :
    written z (instant m)=(bit (writeAt (change z)) (32*phase z+m) ^^ base z m) := by
  have g := path h m 8942
  rw [writeEq,cell,entry,epoch,Bridge.add,←Nat.mul_assoc] at g
  rw [written,cell,instant,Nat.add_assoc]
  exact g

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Nor.Mux
