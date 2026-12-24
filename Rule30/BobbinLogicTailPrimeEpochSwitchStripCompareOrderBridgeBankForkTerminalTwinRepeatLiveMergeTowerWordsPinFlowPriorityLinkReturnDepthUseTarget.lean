import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthUsePhase

/-! On odd epochs the physical read controls the next X.
On the following epoch that very X controls a separate Y.
The two X writes on consecutive reads start with the same
old value and end with different values. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Use

variable {z w : Row} {u x y : Bool} (h : Entry z false u x y)
include h

theorem linked (n : Nat) :
    let p := 2*n+1
    view z p 9=(x ^^ u) ∧
    view z (p+1) 9=(view z p 9 ^^ output z n) ∧
    view z (p+2) 10=(view z (p+1) 10 ^^ view z (p+1) 9) := by
  dsimp only
  obtain ⟨m,q,r⟩ := odd h n
  refine ⟨r,?_,?_⟩
  · rw [(stepAt h (2*n+1)).2.2.1,q,(gate h n).2.2.2.2]
  rw [(stepAt h (2*n+1+1)).2.2.2,(stepAt h (2*n+1)).1,m]
  simp

theorem sameOld (n : Nat) :
    let p := 2*n+1
    let q := 2*(n+1)+1
    view z q 9=view z p 9 ∧ view z (q+1) 9=(!view z (p+1) 9) := by
  obtain ⟨a,b,_⟩ := linked h n
  obtain ⟨c,d,_⟩ := linked h (n+1)
  dsimp only
  rw [d,b,c,a,alternate h n]
  cases x <;> cases u <;> cases output z n <;> decide

theorem downstream (n : Nat) :
    view z (2*(n+1)) 10=(view z (2*n) 10 ^^ output z n) := by
  obtain ⟨a,b,p⟩ := even h n
  obtain ⟨c,d,e⟩ := odd h n
  have q := (gate h n).2.2.2.2
  rw [show 2*(n+1)=2*n+1+1 by omega,
    (stepAt h (2*n+1)).2.2.2,(stepAt h (2*n)).2.2.2,c,e,a,p,q,advanceFlip]
  unfold flip
  cases view z (2*n) 10 <;> cases x <;> cases u <;> cases decide (n%2=1) <;> decide

theorem sameY (r : Entry w false u (!x) y) (n : Nat) :
    view z (2*n) 10=view w (2*n) 10 := by
  induction n with
  | zero =>
    exact (show view z (2*0) 10=y by
      simpa [view,epoch,Bridge.zero] using (pins h).2.2.2).trans
      (by simpa [view,epoch,Bridge.zero] using (pins r).2.2.2.symm)
  | succ n ih =>
    rw [downstream h n,downstream r n,ih,(gate h n).2.2.2.2,(gate r n).2.2.2.2]

theorem second (r : Entry w false u (!x) y) (n : Nat) :
    let p := 2*n+1
    output z n=output w n ∧
    view z (p+1) 9=(!view w (p+1) 9) ∧ view z (p+1) 10=view w (p+1) 10 ∧
    view z (p+2) 10=(!view w (p+2) 10) := by
  have t : view z (2*n+1+1) 10=view w (2*n+1+1) 10 := by
    rw [show 2*n+1+1=2*(n+1) by omega,sameY h r]
  obtain ⟨a,b,c⟩ := linked h n
  obtain ⟨d,e,f⟩ := linked r n
  dsimp only
  rw [c,f,b,e,a,d,t,(gate h n).2.2.2.2,(gate r n).2.2.2.2]
  cases view w (2*n+1+1) 10 <;> cases flip u (n+1) <;> cases x <;> cases u <;> decide

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Use
