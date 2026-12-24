import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthUseRangePins

/-! For every visit, the same eight initial rows give all
payloads, old first targets and live second targets. No
data from a later visit are placed into the initial row. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Use.Range

def schedule (p n d i : Nat) :=
  if i<2 then p*(2*n+1) else p*(2*n+1)+(lag d+1)

def triple (u x y : Bool) : Nat → Bool
  | 0 => u
  | 1 => x
  | _+2 => y

variable {a b : Bool} {z w : Row} {p n d : Nat} {u x y : Bool}

theorem scheduleAt :
    Shows z d 3 (schedule p n d) (triple u x y) ↔
    Inputs (epoch z p (2*n+1)) d u x y := by
  constructor
  · intro g
    refine ⟨g 0 (by decide),g 1 (by decide),?_⟩
    rw [cell,epoch,Bridge.add]
    exact g 2 (by decide)
  intro g i l
  have e : i=0 ∨ i=1 ∨ i=2 := by omega
  rcases e with e|e|e
  · subst i;exact g.payload
  · subst i;exact g.first
  subst i
  have a := g.second
  rw [cell,epoch,Bridge.add] at a
  exact a

theorem allowed {m : Nat} (h : Admits a b d z) (r : RangeOf z w d m) :
    Admits a b d w := by
  intro i g
  exact (r i (Or.inr (by omega))).trans (h i g)

theorem complete (z : Row) (p n d : Nat) (u x y : Bool) :
    ∃w : Row,RangeOf z w d 3 ∧ Inputs (epoch w p (2*n+1)) d u x y ∧
      ∀v : Row,RangeOf z v d 3 → Inputs (epoch v p (2*n+1)) d u x y → v=w := by
  obtain ⟨w,r,h⟩ := all z d 3 (schedule p n d) (triple u x y)
  exact ⟨w,r,scheduleAt.mp h,fun _ g l => unique g r (scheduleAt.mpr l) h⟩

theorem allGates (r : Record (program a b) p d) (h : Admits a b d z)
    (n : Nat) (u x y : Bool) :
    ∃w : Row,RangeOf z w d 3 ∧
      let v := epoch w p (2*n+1)
      Inputs v d u x y ∧ Pulse v d ∧
      cell v (lag d+1) (d+1)=read d u ∧
      cell v (lag d+1) (d+2)=(x ^^ u) ∧
      cell v (lag d+2) (d+3)=operation d u x y := by
  obtain ⟨w,f,t,_⟩ := complete z p n d u x y
  have g := pulse r (allowed h f) n
  exact ⟨w,f,t,g,(simultaneous g t).1,(simultaneous g t).2,nextWrite g t⟩

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Use.Range
