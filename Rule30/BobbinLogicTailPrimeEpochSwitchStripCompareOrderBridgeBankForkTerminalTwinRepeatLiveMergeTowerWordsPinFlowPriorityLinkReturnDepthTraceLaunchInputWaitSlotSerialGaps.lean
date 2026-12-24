import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialComplete
import Rule30.TransitStrideTriple

/-! Apply the existing three-cell return theorem to the
controller. Among every two successive rank transitions
at least one skips a depth. Such a gap can occur as far
from the controller as desired. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial

theorem frame (x : Row) (p : Nat) (j : Int) :
    Ruler.frame x p j=Bridge.east x p j := by
  rw [Ruler.frame,Bridge.site,Int.add_comm]

theorem stride (i : Nat) : rankDepth i+2<rankDepth (i+2) := by
  have a : Transit.Stride.Repeat seed (period i) (atDepth (rankDepth i)+1) := by
    intro j l
    rw [frame]
    exact (rank false false i).2.2.still _ (by unfold rankDepth at l;omega)
  have b := a.three (by unfold period;omega)
  rw [show 4*period i=period (i+2) by rw [double,double];omega] at b
  have g : Mark (entry seed (2^(i+2))) (rankDepth (i+2)) := power _
  by_cases l : rankDepth i+2<rankDepth (i+2)
  · exact l
  have f := b (atDepth (rankDepth (i+2))) (by unfold atDepth;omega)
  have p := g.pos
  rw [frame] at f
  have e := g.one
  change Bridge.east seed (period (i+2)) _=true at e
  rw [f,seed,west false false _ (by unfold atDepth;omega)] at e
  contradiction

theorem gaps (k : Nat) :
    ∃i : Nat,(i=k ∨ i=k+1) ∧ rankDepth i+1<rankDepth (i+1) := by
  have q := stride k
  by_cases b : rankDepth k+1<rankDepth (k+1)
  · exact ⟨k,Or.inl rfl,b⟩
  exact ⟨k+1,Or.inr rfl,by change rankDepth (k+1)+1<rankDepth (k+2);omega⟩

theorem unbounded (limit : Nat) :
    ∃d k : Nat,limit<d ∧ limit<k ∧ Next d k ∧ Missing d := by
  obtain ⟨i,l,a⟩ := gaps limit
  have p : i<rankDepth i := (rank false false i).1
  exact ⟨rankDepth i+1,i+1,by omega,by omega,beyond a,notRank a⟩

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial
