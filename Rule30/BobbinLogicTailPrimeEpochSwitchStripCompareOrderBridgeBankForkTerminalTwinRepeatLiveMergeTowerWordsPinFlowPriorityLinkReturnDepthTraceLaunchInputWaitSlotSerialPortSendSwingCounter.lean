import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingMemory

/-! The second operand is independently initialized by one
pin. The normal mode counts modulo four. In the other mode
the low bit stays high and the high bit always toggles. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing

def preset (x v : Bool) : Row := fun i =>
  if i=atDepth 20 then x ^^ v else row x i

def count (z : Row) (t : Nat) := (result z t).toNat+2*(old z t).toNat

theorem prepared (x v : Bool) : Loaded (preset x v) x := by
  intro i
  rw [preset,if_neg (by unfold atDepth;omega)]
  exact loaded x i

theorem independent (x : Bool) (i : Int) (g : i≠atDepth 20) :
    preset x false i=preset x true i := by simp [preset,g]

theorem bounded (x v : Bool) : Ends (preset x v) := by
  apply Port.finite (clock (prepared x v)) (d:=20)
  intro i l
  rw [preset,if_neg (by omega),row,Return.install,if_neg (by unfold atDepth at l;omega)]

theorem beginAt (x v : Bool) :
    Fire (preset x v) 362 ∧ result (preset x v) 362=x ∧ old (preset x v) 362=v := by
  have h := prepared x v
  change Fire _ (on 0) ∧ result _ (on 0)=x ∧ old _ (on 0)=v
  refine ⟨(pairs h 0).1.start,firstResult h _,?_⟩
  rw [firstValue h,raw,entry,epoch,show 8192*(2*(32*0))=0 by decide,Bridge.zero,preset,if_pos rfl]
  cases x <;> cases v <;> decide

variable {z : Row} {t s : Nat}

theorem increment (h : Loaded z false) (a : NextHit z t s) :
    count z s=(count z t+1)%4 := by
  have e := step h a
  rw [count,count,e.low,e.recall,e.change]
  cases result z t <;> cases old z t <;> decide

theorem alternative (h : Loaded z true) (a : NextHit z t s) :
    result z t=true ∧ result z s=true ∧ old z s=(!old z t) := by
  have p : result z t=true := by
    obtain ⟨n,rfl|rfl⟩ := (schedule h).mp a.start
    · exact firstResult h n
    exact secondResult h n
  have e := step h a
  rw [e.low,e.recall,e.change,p]
  simp

theorem live (x v : Bool) (t : Nat) (a : Fire (preset x v) t) :
    ∃s,NextHit (preset x v) t s ∧ Step (preset x v) t s x := by
  have h := prepared x v
  obtain ⟨s,g⟩ := always h a
  exact ⟨s,g,step h g⟩

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing
