import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotPayload

/-! On a generated address, the comparison changes on its
next visit exactly if the next generated depth is adjacent.
This holds for arbitrary initial payload and western tail. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot

def adjacent (i : Nat) := decide (rankDepth i+1=rankDepth (i+1))

theorem firstBit (i : Nat) :
    entry seed (2^(i+1)) (atDepth (rankDepth i+1))=adjacent i := by
  have q : Mark (entry seed (2^(i+1))) (rankDepth (i+1)) := power _
  have a := (follows i).more
  rw [adjacent]
  by_cases g : rankDepth i+1=rankDepth (i+1)
  · rw [decide_eq_true g,g,q.one]
  rw [decide_eq_false g]
  exact q.clear _ (by omega) (by omega)

theorem xorCancel {a b c : Bool} (h : (a ^^ b)=(a ^^ c)) : c=b := by
  cases a <;> cases b <;> cases c <;> first | rfl | contradiction

theorem gap (i : Nat) : update (rankDepth i) (i+1)=adjacent i := by
  have a := (follows i).more
  have g : Mark (entry seed (2^(i+1))) (rankDepth (i+1)) := power _
  have f : Match (entry seed (2^(i+1))) seed (atDepth (rankDepth i+1)) := by
    intro j l
    exact prefixAt (returnAt Launch.original _) g j (by unfold atDepth at *;omega)
  have q := edge f (period i)
  have p : seed (atDepth (rankDepth i+1))=false :=
    west false false _ (by unfold atDepth;omega)
  rw [firstBit,p,Bool.xor_false] at q
  have t : Mark (entry seed (2^i)) (rankDepth i) := power _
  have b := payload (returnAt Launch.original _) t (i+1)
  rw [Orbit.sum,Nat.add_comm (2^i),← Orbit.sum] at b
  exact xorCancel (q.symm.trans b)

theorem compare {z : Row} (h : Controller z) {i : Nat} (m : Mark z (rankDepth i))
    (n : Nat) :
    comparison (entry z (2^(i+1)*n)) (rankDepth i)=
      (comparison z (rankDepth i) ^^ (adjacent i && decide (n%2=1))) := by
  rw [gate h m (follows i),gap]

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot
