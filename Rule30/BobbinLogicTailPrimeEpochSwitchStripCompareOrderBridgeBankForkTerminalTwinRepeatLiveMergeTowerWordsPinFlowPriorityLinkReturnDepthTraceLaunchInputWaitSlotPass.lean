import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotBranch

/-! When there is a generated gap, the other comparison
value permits and actually produces a read beyond the
candidate on any finite input. The first examples are
the depths seven and eight, then a gap at nine. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot

variable {i s : Nat} {z : Row}

theorem passes (h : Controller z) (f : Ends z) (m : Mark (entry z s) (rankDepth i))
    (a : rankDepth i+1<rankDepth (i+1)) :
    (∃d : Nat,rankDepth i+1<d ∧ Visit z d) ↔
      comparison (entry z s) (rankDepth i)=polarity (period i) (rankDepth i) := by
  constructor
  · rintro ⟨d,l,v⟩
    by_cases q : comparison (entry z s) (rankDepth i)=polarity (period i) (rankDepth i)
    · exact q
    have p := (selectsCap h m a q d).mp v
    omega
  intro q
  obtain ⟨_,_,_,d,l,v,_,_,p⟩ := selects h f s i m
  change rankDepth i<d at l
  have u : d≠rankDepth i+1 := fun w => p.mp w q
  exact ⟨d,by omega,_,v⟩

theorem seven : rankDepth 0=7 := distinct (power 0) (generated 0).1

theorem eight : rankDepth 1=8 := by
  have p : comparison (entry seed (2*0+1)) 7=true :=
    (generated 0).2.1.trans ((Use.gate Use.original 0).2.2.2.2.trans (by decide))
  rcases (generated 0).2.2 with a|a
  · exact distinct (power 1) a.2.1
  rw [a.1] at p
  contradiction

theorem nine : rankDepth 1+1<rankDepth 2 := by
  have p : comparison (entry seed (2*1+1)) 7=false :=
    (generated 1).2.1.trans ((Use.gate Use.original 1).2.2.2.2.trans (by decide))
  rcases (generated 1).2.2 with a|⟨_,d,l,g⟩
  · rw [a.1] at p
    contradiction
  have q : rankDepth 2=d := distinct (power 2) g
  rw [eight,q]
  omega

theorem lowEight : polarity (period 1) (rankDepth 1)=false := by
  have a : Mark (entry seed (2^1)) (rankDepth 1) := power 1
  have q : ∃d : Nat,rankDepth 1+1<d ∧ Visit seed d :=
    ⟨_,nine,_,power 2⟩
  rw [← (passes Launch.original Input.finite a nine).mp q]
  have p : comparison (entry seed (2*0+1)) 7=true :=
    (generated 0).2.1.trans ((Use.gate Use.original 0).2.2.2.2.trans (by decide))
  rcases (generated 0).2.2 with v|v
  · rw [eight] at a ⊢
    rw [computed (returnAt Launch.original _) a]
    change Use.Range.read 8 (entry seed (2*0+1+1) (atDepth 9))=false
    rw [v.2.2];decide
  rw [v.1] at p
  contradiction

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot
