import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputGenerated

/-! The unmodified seed takes both branches on alternating
visits. The longer branch includes arbitrarily deep addresses. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input

theorem finite : Ends seed :=
  ⟨-26,by decide,Return.data Launch.original,west false false⟩

theorem power (k : Nat) : Mark (entry seed (2^k)) (depth false false k) := by
  have r := (rank false false k).2.2
  refine ⟨r.pos,r.change,?_⟩
  intro i l g
  exact (r.still _ (by unfold atDepth;omega)).trans (west _ _ _ (by unfold atDepth;omega))

theorem advance (z : Row) (s : Nat) :
    entry z (s+1)=Bridge.east (entry z s) 8192 := by
  rw [entry,entry,epoch,epoch,Nat.mul_succ,Bridge.add]

theorem generated (n : Nat) :
    let z := entry seed (2*n+1)
    let w := entry seed (2*n+1+1)
    let v := comparison z 7
    Mark z 7 ∧ v=Use.output seed n ∧
      ((v=true ∧ Mark w 8 ∧ w (atDepth 9)=true) ∨
       (v=false ∧ ∃d : Nat,10≤d ∧ Mark w d)) := by
  have h := Use.installed Use.original (2*n+1)
  obtain ⟨p,q,x⟩ := Use.odd Use.original n
  rw [p,q,x] at h
  have e : comparison (entry seed (2*n+1)) 7=Use.output seed n :=
    (data h).trans (Use.gate Use.original n).2.2.2.2.symm
  refine ⟨marked h,e,?_⟩
  obtain ⟨_,g,b,c⟩ := route h
  dsimp only
  rw [advance seed (2*n+1)]
  by_cases f : comparison (entry seed (2*n+1)) 7=true
  · refine Or.inl ⟨f,b f,?_⟩
    exact g.trans (by change (false ^^ comparison (entry seed (2*n+1)) 7)=true;rw [f];rfl)
  have u : comparison (entry seed (2*n+1)) 7=false := Bool.eq_false_iff.mpr f
  obtain ⟨d,v⟩ := existsMark finite (by omega : 0<2*n+1+1)
  rw [advance seed (2*n+1)] at v
  obtain ⟨l,r⟩ := c u d v
  have k : d≠9 := fun e => Bool.noConfusion (r.mp e)
  exact Or.inr ⟨u,d,by omega,v⟩

theorem deeper (limit : Nat) :
    ∃n d : Nat,limit<d ∧
      comparison (entry seed (2*n+1)) 7=false ∧
      Mark (entry seed (2*n+1+1)) d ∧ Seen (entry seed (2*n+1+1)) (lag d) := by
  let k := limit+10
  let n := 2^k-1
  let d := depth false false (k+1)
  have q : 0<2^k := Nat.pow_pos (by decide)
  have p : 2*n+1+1=2^(k+1) := by unfold n;rw [Nat.pow_succ];omega
  have l : k+1<d := (rank false false (k+1)).1
  have f : Mark (entry seed (2*n+1+1)) d := by rw [p];exact power _
  refine ⟨n,d,by unfold k at *;omega,?_,f,(locate (returnAt Launch.original _) f).1⟩
  rcases (generated n).2.2 with e|e
  · have g := f.clear 8 (by decide) (by unfold k at *;omega)
    rw [e.2.1.one] at g
    contradiction
  exact e.1

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input
