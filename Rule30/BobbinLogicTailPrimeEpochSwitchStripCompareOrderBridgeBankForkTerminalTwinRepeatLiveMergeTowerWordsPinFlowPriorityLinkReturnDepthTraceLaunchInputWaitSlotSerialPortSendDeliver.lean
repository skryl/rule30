import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSpace

/-! A computed comparison controls a write arbitrarily far
away. The target and the following operands are independent
literal bits. This construction uses no adjusted payloads. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send
open Use (cell)

def target (i p : Nat) := port i+2*p

def state (x : Row) (i s : Nat) := entry x (s+2^i)

def old (x : Row) (i p : Nat) := x (atDepth (target i p))

def result (x : Row) (i s p : Nat) := old x i p ^^ choice x i s

structure Delivered (x : Row) (i s p n : Nat) : Prop where
  source : Mark (entry x s) (rankDepth i)
  written : state x i s (atDepth (port i))=choice x i s
  raw : x (atDepth (port i))=choice x i s
  selects : Mark (state x i s) (port i) ↔ choice x i s=true
  untouched : ∀t : Nat,t<p → cell (state x i s) t (target i p)=old x i p
  toggled : cell (state x i s) p (target i p)=result x i s p
  kept : ∀j : Nat,0<j → j≤n →
    cell (state x i s) p (target i p+j)=x (atDepth (target i p+j))

variable {x : Row} {i s p n : Nat}

theorem reload (r : ResumeAt x i (target i p+n) s)
    (a : Empty x (port i) (target i p)) :
    Empty (state x i s) (port i) (target i p) := by
  intro j u v
  exact (r.2 _ (by unfold atDepth;omega)).trans (a j u v)

theorem deliver (h : Controller x) (a : Empty x (port i) (target i p))
    (l : 0<p) (g : Room p n) (r : ResumeAt x i (target i p+n) s) :
    Delivered x i s p n := by
  obtain ⟨f,b,v⟩ := chosen h r (by unfold target;omega)
  have q := reload r a
  have o : state x i s (atDepth (target i p))=old x i p :=
    r.2 _ (by unfold atDepth;omega)
  refine ⟨r.1,f,b,v,fun t e => (before q t e).trans o,?_,?_⟩
  · refine (arrives l q).trans ?_
    change (state x i s (atDepth (target i p)) ^^ state x i s (atDepth (port i)))=_
    rw [o,state,f];rfl
  intro j u w
  exact (retained q g j u w).trans (r.2 _ (by unfold atDepth target;omega))

theorem repeatAt (h : Controller x) (c : Clear x (rankDepth i))
    (a : Empty x (port i) (target i p)) (l : 0<p) (g : Room p n) (j : Nat) :
    Delivered x i (start i (target i p+n) j) p n :=
  deliver h a l g (recurring h c _ _)

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send
