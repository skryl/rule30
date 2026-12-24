import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputPair

/-! At the first generated depth the comparison chooses
the immediately following launch's address. When it is high,
the newly written X is that launch's incoming payload. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input

variable {z : Row} {m u x y : Bool}

theorem clear (h : Use.Entry z m u x y) (i : Nat) (l : 0<i) (r : i<7) :
    z (atDepth i)=false := by
  have g := (Use.layout m u x y).2.2.2.2.1 ⟨6-i,by omega⟩
  dsimp only at g
  rw [← h,show -36+↑(6-i+4:Nat)=atDepth i by unfold atDepth;omega] at g
  exact g

theorem marked (h : Use.Entry z true u x y) : Mark z 7 :=
  ⟨by decide,(Use.pins h).1,clear h⟩

theorem data (h : Use.Entry z true u x y) : comparison z 7=u := by
  rw [computed (Use.ready h) (marked h)]
  change Use.Range.read 7 (z (atDepth 8))=u
  rw [(Use.pins h).2.1]
  cases u <;> decide

theorem enabled (h : Use.Entry z false true x y) : Mark z 8 := by
  obtain ⟨a,b,_⟩ := Use.pins h
  refine ⟨by decide,b,?_⟩
  intro i l r
  by_cases g : i=7
  · subst i;exact a
  exact clear h i l (by omega)

theorem bypass (h : Use.Entry z false false x y) {d : Nat} (r : Mark z d) :
    8<d ∧ (d=9 ↔ x=true) := by
  obtain ⟨a,b,c,_⟩ := Use.pins h
  have e : 8<d := by
    have g := r.one
    by_cases l : d<7
    · rw [clear h d r.pos l] at g;contradiction
    by_cases q : d=7
    · rw [q,a] at g;contradiction
    by_cases p : d=8
    · rw [p,b] at g;contradiction
    omega
  refine ⟨e,?_⟩
  constructor
  · intro g;subst d;exact c.symm.trans r.one
  intro g
  by_cases p : d=9
  · exact p
  rw [r.clear _ (by decide) (by omega),g] at c;contradiction

private theorem flags {w : Row}
    (h : Use.Entry w false u (x ^^ u) y) :
    (u=true → Mark w 8) ∧ (u=false → ∀d : Nat,Mark w d → 8<d ∧ (d=9 ↔ x=true)) := by
  constructor
  · intro e;subst u;exact enabled h
  intro e d r
  subst u
  simpa only [Bool.xor_false] using bypass h r

theorem route (h : Use.Entry z true u x y) :
    let w := Bridge.east z 8192
    let v := comparison z 7
    w (atDepth 8)=v ∧ w (atDepth 9)=(x ^^ v) ∧
    (v=true → Mark w 8) ∧ (v=false → ∀d : Nat,Mark w d → 8<d ∧ (d=9 ↔ x=true)) := by
  have a := Use.advance h
  have f : Use.Entry (Bridge.east z 8192) false u (x ^^ u) (y ^^ true ^^ x) := by
    simpa only [Bool.not_true,Bool.xor_false] using a
  dsimp only
  rw [data h]
  obtain ⟨_,p,q,_⟩ := Use.pins f
  exact ⟨p,q,flags f⟩

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input
