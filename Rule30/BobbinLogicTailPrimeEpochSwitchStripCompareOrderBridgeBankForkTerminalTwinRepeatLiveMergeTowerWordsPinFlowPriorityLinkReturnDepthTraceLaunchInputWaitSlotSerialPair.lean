import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialOne

/-! At any rank followed by a gap, the first comparison
difference sends one orbit to the adjacent marker and the
other past it. The one-pin orbit alarms at a known launch.
The blank orbit never does. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial

theorem splitAt {i : Nat} (a : rankDepth i+1<rankDepth (i+1)) :
    let d := rankDepth i
    let y := pin (d+1)
    let n := 2^i
    comparison (entry seed n) d=polarity (period i) d ∧
    comparison (entry y n) d≠polarity (period i) d ∧
    Mark (entry y (n+n)) (d+1) ∧ Mark (entry seed (n+n)) (rankDepth (i+1)) ∧
    First y (2^(i+2)) := by
  have f : Mark (entry seed (2^i)) (rankDepth i) := power i
  have q : ∃d : Nat,rankDepth i+1<d ∧ Visit seed d := ⟨_,a,_,power _⟩
  have p := (passes Launch.original Input.finite f a).mp q
  have v : comparison (entry (pin (rankDepth i+1)) (2^i)) (rankDepth i)≠
      polarity (period i) (rankDepth i) := by rw [opposed,p];simp
  have g : Controller (pin (rankDepth i+1)) := controller (by omega) false
  have b := (chooses (returnAt g _) (used i) (rank false false i).2.2).mpr v
  rw [← Input.add] at b
  refine ⟨p,v,b,?_,firstAlarm (by omega) (notRank a) (beyond a)⟩
  dsimp only
  rw [← Nat.mul_two,← Nat.pow_succ]
  exact power _

theorem latePair (limit : Nat) :
    ∃i : Nat,limit<2^i ∧ limit<rankDepth i ∧
      let d := rankDepth i
      let y := pin (d+1)
      let n := 2^i
      (∀j : Nat,0<j → j<n →
        ∃e : Nat,e<d ∧ Mark (entry seed j) e ∧ Mark (entry y j) e ∧
          comparison (entry y j) e=comparison (entry seed j) e) ∧
      Mark (entry seed n) d ∧ Mark (entry y n) d ∧
      comparison (entry y n) d=(!comparison (entry seed n) d) ∧
      Mark (entry y (n+n)) (d+1) ∧
      (∃e : Nat,d+1<e ∧ Mark (entry seed (n+n)) e) ∧
      First y (2^(i+2)) ∧ ∀j : Nat,¬Alarm seed j := by
  obtain ⟨i,l,a⟩ := gaps limit
  have q : i<2^i := Nat.lt_two_pow_self
  have v : i<rankDepth i := (rank false false i).1
  obtain ⟨_,_,p,r,b⟩ := splitAt a
  exact ⟨i,by omega,by omega,fun _ x t => earlier x t,power i,used i,
    opposed i,p,⟨_,a,r⟩,b,blank⟩

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial
