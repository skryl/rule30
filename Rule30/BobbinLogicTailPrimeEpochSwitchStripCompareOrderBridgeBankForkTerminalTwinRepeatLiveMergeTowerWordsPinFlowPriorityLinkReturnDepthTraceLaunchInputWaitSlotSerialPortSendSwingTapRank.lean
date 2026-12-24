import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapBlock

/-! A blank tail generates a strictly increasing hierarchy
of first markers. Positions are relative to the B cell. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap

def slice (z : Row) : Row := fun i => z (i-22)

def depth (z : Row) (i : Nat) := Trace.scan (slice (Bridge.east z (block i))) (2*block i)

theorem sliceAt (z : Row) (i : Nat) :
    slice z (atDepth i)=z (atDepth (22+i)) := by
  rw [slice,show atDepth i-22=atDepth (22+i) by unfold atDepth;omega]

variable {z : Row} {i d : Nat} (h : Active z) (f : Port.Stops z 22)
include h f

theorem bound (i : Nat) :
    depth z i≤2*block i ∧ Has (Bridge.east z (block i)) (depth z i) := by
  obtain ⟨d,b,g⟩ := generated h f (long i)
  have v : d≤2*block i := by omega
  have e : depth z i=d := by
    refine Trace.found g.pos ?_ ?_ _ v
    · rw [sliceAt,g.one]
    intro j l u
    rw [sliceAt,g.clear j l u]
  rw [e];exact ⟨v,g⟩

theorem beyond (i : Nat) : i<depth z i := by
  have g := (bound h f i).2
  by_cases a : i<depth z i
  · exact a
  have c := g.one
  have p := g.pos
  rw [growth h i _ (by unfold atDepth;omega),f _ (by unfold atDepth;omega)] at c
  contradiction

theorem record (i : Nat) : Depth.Record z (block i) (22+depth z i) := by
  have g := (bound h f i).2
  refine ⟨by omega,g.one,?_⟩
  intro j l
  by_cases a : atDepth 22≤j
  · exact growth h i _ (by unfold atDepth at *;omega)
  have e := g.clear (-48-j).toNat (by unfold atDepth at *;omega)
    (by unfold atDepth at *;omega)
  rw [show atDepth (22+(-48-j).toNat)=j by unfold atDepth at *;omega] at e
  exact e.trans (f _ (by omega)).symm

theorem increase (i : Nat) : depth z i<depth z (i+1) := by
  by_cases a : depth z i<depth z (i+1)
  · exact a
  have q := (record h f (i+1)).change
  have p := (bound h f (i+1)).2.pos
  rw [recurrence,Depth.twice (record h f i).still _ (by unfold atDepth;omega),
    f _ (by unfold atDepth;omega)] at q
  contradiction

theorem rises : depth z 0=1 := by
  have g := (bound h f 0).2
  apply (shortest g).mpr
  change turn z 4 (atDepth 23)=true
  rw [first h,f _ (by unfold atDepth;omega)];rfl

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap
