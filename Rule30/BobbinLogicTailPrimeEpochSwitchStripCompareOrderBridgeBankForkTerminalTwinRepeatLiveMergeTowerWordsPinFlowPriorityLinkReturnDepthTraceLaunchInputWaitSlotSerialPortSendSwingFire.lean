import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingClock

/-! No launch number is supplied to the detector. The
clock and the matching rule use 52 cells of one row and
exclude the value of the control. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing

def Fire (z : Row) (t : Nat) :=
  Tick z t ∧ matchWord (Use.cell z t)=true

def on (n : Nat) := instant (32*n)

def off (n : Nat) := instant (32*n+1)

variable {z : Row} {x : Bool} {m t : Nat}

theorem elapsed (z : Row) (m d : Nat) :
    Use.cell z (instant m) d=Use.cell (entry z (2*m)) 362 d := by
  rw [Use.cell,Use.cell,entry,epoch,Bridge.add,← Nat.mul_assoc,instant]

theorem cells (h : Loaded z x) (m d : Nat) (l : 8≤d) (u : d≤19) :
    Use.cell z (instant m) d=data x m d := (elapsed z m d).trans (delayed h m d l u)

theorem valid (h : Loaded z x) : Fire z t ↔ ∃m : Nat,t=instant m ∧ m%32<2 := by
  have g (n : Nat) : matchWord (Use.cell z (instant n))=decide (n%32<2) := by
    rw [← (table x n).2.2,matchWord,matchWord]
    simp only [cells h n 12 (by decide) (by decide),cells h n 19 (by decide) (by decide),
      cells h n 16 (by decide) (by decide),cells h n 18 (by decide) (by decide),
      cells h n 17 (by decide) (by decide),cells h n 15 (by decide) (by decide)]
  rw [Fire,identified h]
  constructor
  · rintro ⟨⟨n,rfl⟩,a⟩
    exact ⟨n,rfl,of_decide_eq_true ((g n).symm.trans a)⟩
  rintro ⟨n,rfl,a⟩
  exact ⟨⟨n,rfl⟩,(g n).trans (decide_eq_true a)⟩

theorem schedule (h : Loaded z x) : Fire z t ↔ ∃n : Nat,t=on n ∨ t=off n := by
  rw [valid h]
  constructor
  · rintro ⟨n,rfl,l⟩
    refine ⟨n/32,?_⟩
    unfold on off instant;omega
  rintro ⟨n,e|e⟩
  · exact ⟨32*n,e,by omega⟩
  exact ⟨32*n+1,e,by omega⟩

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing
