import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingColumn

/-! The next destination can start either high or low.
All calculations hold for any contents further west. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing
open Use (cell)

def raw (z : Row) (m : Nat) := entry z (2*m) (atDepth 20)

def old (z : Row) (t : Nat) := cell z (t+4) 20

def written (z : Row) (t : Nat) := cell z (t+6) 20

variable {z : Row} {x : Bool}

theorem same {u v : Row} {a : Nat} (f : Frame u (-45) a)
    (g : Frame v (-46) (a <<< 1)) : Match u v (-46) := by
  intro i l
  have p := f (i+45).toNat
  have q := g ((i+45).toNat+1)
  rw [show -45+↑(i+45).toNat=i by omega] at p
  rw [show -46+↑((i+45).toNat+1:Nat)=i by omega,Nat.testBit_shiftLeft,
    decide_eq_true (show 1≤(i+45).toNat+1 by omega),Bool.true_and,Nat.add_sub_cancel] at q
  exact p.trans q.symm

theorem bit (h : Loaded z x) (m t : Nat) :
    cell (entry z (2*m)) t 20=
      ((weave extended t).testBit (lane x m) ^^ raw z m) := by
  obtain ⟨a,f,g⟩ := packed h m
  have p := Return.load (-46) (a <<< 1) (fun _ => false)
  have v := Return.here p
  rw [Nat.testBit_shiftLeft,decide_eq_false (by decide : ¬1≤0),Bool.false_and] at v
  have c := (Return.here (flow p t)).trans (woven (leading g) t 0).symm
  rw [cell,show atDepth 20= -46 by decide,edge (same f p),c,v,Bool.xor_false]
  rw [Nat.mul_zero,Nat.zero_add,raw,show atDepth 20= -46 by decide]

theorem update (h : Loaded z x) (m : Nat) :
    raw z (m+1)=(delta.testBit (lane x m) ^^ raw z m) := by
  have g := bit h m 16384
  rw [column cycle] at g
  rw [raw,Nat.mul_succ,←Orbit.sum]
  exact g

theorem value (h : Loaded z x) (m : Nat) :
    old z (instant m)=(localMask.testBit (lane x m) ^^ raw z m) := by
  have g := bit h m 366
  rw [column short,cell,entry,epoch,Bridge.add,←Nat.mul_assoc] at g
  rw [old,cell,instant,Nat.add_assoc]
  exact g

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing
