import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputTiming

/-! The newly computed comparison travels to the next
candidate marker position. One polarity bit depends on the
rank alone. The payload and all additional targets are free. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input

def comparison (z : Row) (d : Nat) := Use.cell z (lag d+1) (d+1)

def polarity (p d : Nat) :=
  comparison (Bridge.east seed p) d ^^ Bridge.east seed (p+p) (atDepth (d+1))

variable {z : Row} {p d e : Nat} (h : Controller z) (m : Mark z d)
include h m

theorem computed :
    comparison z d=Use.Range.read d (z (atDepth (d+1))) := by
  have a : Use.Range.Inputs z d (z (atDepth (d+1))) (z (atDepth (d+2)))
      (Use.cell z (lag d+1) (d+3)) := ⟨rfl,rfl,rfl⟩
  exact (Use.Range.simultaneous (pulse h m) a).1

variable (r : Record seed p d)
include r

theorem alignedAt : Match z (Bridge.east seed p) (atDepth (d+1)) := by
  intro i l
  by_cases q : atDepth d<i
  · exact (prefixAt h m i q).trans (r.still i q).symm
  rw [show i=atDepth d by unfold atDepth at *;omega,m.one,r.change]

theorem cleared (i : Nat) (l : 0<i) (v : i≤d) :
    Bridge.east z p (atDepth i)=false := by
  have g := carried (alignedAt h m r) p (atDepth i) (by unfold atDepth;omega)
  rw [Bridge.add,twice r.still _ (by unfold atDepth;omega)] at g
  exact g.trans (west false false _ (by unfold atDepth;omega))

theorem transfer :
    Bridge.east z p (atDepth (d+1))=(comparison z d ^^ polarity p d) := by
  have g := alignedAt h m r
  have f := edge g p
  rw [Bridge.add] at f
  have v := edge g (lag d+1)
  rw [f,polarity,comparison,Use.cell,v]
  have e : ∀a b c : Bool,(a ^^ c)=((b ^^ c) ^^ (b ^^ a)) := by decide
  exact e _ _ _

theorem chooses :
    Mark (Bridge.east z p) (d+1) ↔ comparison z d≠polarity p d := by
  have g : ∀a b : Bool,(a ^^ b)=true ↔ a≠b := by decide
  rw [← g,← transfer h m r]
  exact ⟨fun f => f.one,fun u => ⟨by omega,u,fun _ l v => cleared h m r _ l (by omega)⟩⟩

theorem next (v : Mark (Bridge.east z p) e) :
    d<e ∧ (e=d+1 ↔ comparison z d≠polarity p d) := by
  have u : d<e := by
    by_cases q : d<e
    · exact q
    have f := v.one
    rw [cleared h m r e v.pos (by omega)] at f
    contradiction
  refine ⟨u,?_⟩
  rw [← chooses h m r]
  constructor
  · intro q;rw [← q];exact v
  intro f
  by_cases l : e=d+1
  · exact l
  have g := f.one
  rw [v.clear _ (by omega) (by omega)] at g
  contradiction

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input
