import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthUseRangeLive

/-! Location of the two writes. They are consecutive
updates of the same physical site. The comparison sits
at the adjacent site and is the right input to the second. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Use.Range

def date (p n d : Nat) := p*(2*n+1)+lag d

def center (p n d : Nat) : Int := ↑(p*(2*n+1):Nat)+sensor d-↑(lag d)

def Actions (z : Row) (p n d : Nat) (u x y : Bool) :=
  let t := date p n d
  let j := center p n d
  let r := Rule30.run z
  r t (j-2)=flip x (lag d) ∧ r t (j-1)=flip u (lag d) ∧ r t j=false ∧
  r (t+1) (j-2)=y ∧ r (t+1) (j-1)=(x ^^ u) ∧ r (t+1) j=read d u ∧
  r (t+2) (j-1)=operation d u x y

theorem point (z : Row) (p n d t i : Nat) :
    cell (epoch z p (2*n+1)) (lag d+t) (d+i)=
      Rule30.run z (date p n d+t) (center p n d+↑t-↑i) := by
  rw [cell,epoch,Bridge.add,Bridge.site,date,center,← Nat.add_assoc]
  have g := aligned d
  unfold atDepth at *
  congr 1
  omega

variable {a b : Bool} {p n d : Nat} {z : Row} {u x y : Bool}

theorem sameSite (h : Pulse (epoch z p (2*n+1)) d)
    (g : Inputs (epoch z p (2*n+1)) d u x y) : Actions z p n d u x y := by
  obtain ⟨b,c⟩ := phase h g (Nat.le_refl _)
  obtain ⟨r,s⟩ := simultaneous h g
  have f := g.second
  have v := nextWrite h g
  have l := h.low
  have base (i : Nat) : cell (epoch z p (2*n+1)) (lag d) (d+i)=
      Rule30.run z (date p n d) (center p n d-↑i) := by
    simpa using point z p n d 0 i
  rw [base 1] at b
  rw [base 2] at c
  have q := base 0
  simp only [Nat.add_zero] at q
  rw [q] at l
  rw [point _ _ _ _ 1 1,show center p n d+↑(1:Nat)-↑(1:Nat)=center p n d by omega] at r
  rw [point _ _ _ _ 1 2,show center p n d+↑(1:Nat)-↑(2:Nat)=center p n d-1 by omega] at s
  rw [point _ _ _ _ 1 3,show center p n d+↑(1:Nat)-↑(3:Nat)=center p n d-2 by omega] at f
  rw [point _ _ _ _ 2 3,show center p n d+↑(2:Nat)-↑(3:Nat)=center p n d-1 by omega] at v
  refine ⟨c,b,?_,f,s,r,v⟩
  simpa using l

theorem actual (r : Record (program a b) p d) (h : Admits a b d z) (n : Nat) :
    let w := epoch z p (2*n+1)
    Actions z p n d (w (atDepth (d+1))) (w (atDepth (d+2))) (cell w (lag d+1) (d+3)) :=
  sameSite (pulse r h n) ⟨rfl,rfl,rfl⟩

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Use.Range
