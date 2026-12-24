import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputBranch

/-! The branch is read at the physical comparison site.
It selects between the very next depth and a strictly deeper
read on a subsequent launch. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input
open Carrier (ray)

theorem physical (z : Row) (n d : Nat) :
    comparison (entry z n) d=
      Rule30.run z (8192*n+lag d+1) (↑(8192*n:Nat)+sensor d-↑(lag d)) := by
  rw [comparison,entry,Use.physical]
  have g := aligned d
  unfold atDepth at *
  congr 1 <;> omega

theorem add (z : Row) (n k : Nat) :
    entry z (n+2^k)=Bridge.east (entry z n) (period k) := by
  rw [entry,entry,epoch,epoch,period,Bridge.add,Nat.mul_add]

theorem selects {z : Row} (h : Controller z) (a : Ends z) (s k : Nat)
    (m : Mark (entry z s) (depth false false k)) :
    let d := depth false false k
    let u := entry z s
    let v := entry z (s+2^k)
    let c := comparison u d
    lag d+2≤period k ∧ Seen u (lag d) ∧
    c=Use.Range.read d (u (atDepth (d+1))) ∧
    ∃e : Nat,d<e ∧ Mark v e ∧ Seen v (lag e) ∧ address v (lag e)=e ∧
      (e=d+1 ↔ c≠polarity (period k) d) := by
  have g := returnAt h s
  have r := (rank false false k).2.2
  have l : 0<s+2^k := by have p : 0<2^k := Nat.pow_pos (by decide);omega
  obtain ⟨e,f⟩ := existsMark a l
  obtain ⟨u,v⟩ := locate (returnAt h _) f
  have p := f
  rw [add] at p
  obtain ⟨q,b⟩ := next g m r p
  exact ⟨early k,(locate g m).1,computed g m,e,q,f,u,v,b⟩

theorem reset {z : Row} (h : Controller z) (n d : Nat) :
    Match (entry z (2^d*n)) z (-27-↑d) := by
  rw [entry,epoch,← Nat.mul_assoc]
  exact scale (memory h d) n

theorem persists {z : Row} {d : Nat} (h : Controller z) (m : Mark z d) (n : Nat) :
    Mark (entry z (2^(d+1)*n)) d ∧
    comparison (entry z (2^(d+1)*n)) d=comparison z d := by
  have g := reset h n (d+1)
  have q : Mark (entry z (2^(d+1)*n)) d := by
    refine ⟨m.pos,?_,?_⟩
    · rw [g _ (by unfold atDepth;omega),m.one]
    intro i l u
    rw [g _ (by unfold atDepth;omega),m.clear i l u]
  refine ⟨q,?_⟩
  rw [computed (returnAt h _) q,computed h m,g _ (by unfold atDepth;omega)]

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input
