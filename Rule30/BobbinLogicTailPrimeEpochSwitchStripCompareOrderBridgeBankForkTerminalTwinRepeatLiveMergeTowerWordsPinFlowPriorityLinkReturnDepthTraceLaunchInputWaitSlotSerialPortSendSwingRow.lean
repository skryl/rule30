import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingRotate

/-! One fixed finite initial row for each value of X.
All eastern rays start in the indicated 58-bit suffix.
Anything further west is immaterial. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing

def Loaded (z : Row) (x : Bool) := Frame z (-45) (initial x)

def row (x : Bool) := Return.install (-45) (initial x) (fun _ => false)

variable {z : Row} {x : Bool}

theorem loaded (x : Bool) : Loaded (row x) x := Return.load _ _ _

theorem clock (h : Loaded z x) : Controller z := by
  have e : initial x >>> 19=code false false true := by cases x <;> decide +kernel
  intro i
  rw [←e,Nat.testBit_shiftRight,show -26+↑i= -45+↑(19+i:Nat) by omega]
  exact h _

theorem blank (h : Loaded z x) : Clear z 7 := by
  have f : ∀i : Fin 7,(initial x).testBit (12+i.val)=false := by
    cases x <;> decide +kernel
  intro j a b
  rw [show atDepth j= -45+↑(12+(7-j):Nat) by unfold atDepth;omega]
  exact (h _).trans (f ⟨7-j,by omega⟩)

theorem ends (x : Bool) : Ends (row x) := by
  apply Port.finite (clock (loaded x)) (d:=19)
  intro i l
  rw [row,Return.install,if_neg (by unfold atDepth at l;omega)]

theorem packed (h : Loaded z x) (m : Nat) :
    ∃a : Nat,Frame (entry z (2*m)) (-45) a ∧ Lane (lane x m) first a := by
  induction m with
  | zero =>
    rw [entry,epoch,Nat.mul_zero,Bridge.zero]
    exact ⟨initial x,h,enters x⟩
  | succ m ih =>
    obtain ⟨a,b,c⟩ := ih
    have e := woven c 16384
    rw [turn] at e
    rw [Nat.mul_succ,←Orbit.sum]
    refine ⟨_,flow b 16384,fun i => ?_⟩
    rw [← rotate]
    exact e i

theorem read (h : Loaded z x) (m t d : Nat) (l : d≤19) :
    Use.cell (entry z (2*m)) t d=(weave first t).testBit (64*(19-d)+lane x m) := by
  obtain ⟨a,b,c⟩ := packed h m
  rw [Use.cell,show atDepth d= -45+↑(19-d:Nat) by unfold atDepth;omega]
  exact ((flow b t) (19-d)).trans (woven c t _).symm

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing
