import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputSelect

/-! A family of finite initial patches differing at a
single ordinary cell. Neither branch is computed by the
encoder. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input

def packet (d : Nat) (u : Bool) : Row := fun i =>
  if i=atDepth d then true else if i=atDepth (d+1) then u else seed i

theorem literal (d : Nat) (u : Bool) : packet d u (atDepth (d+1))=u := by
  rw [packet,if_neg (by unfold atDepth;omega),if_pos rfl]

theorem other (d : Nat) (i : Int) (l : i≠atDepth (d+1)) :
    packet d false i=packet d true i := by simp [packet,l]

theorem front (d t : Nat) :
    Use.cell (packet d false) t (d+1)=(!Use.cell (packet d true) t (d+1)) := by
  have h : Match (packet d false) (packet d true) (atDepth (d+1)) :=
    fun i l => other d i (by omega)
  rw [Use.cell,Use.cell,edge h t,literal,literal]
  simp

variable {d : Nat} (l : 0<d)
include l

theorem controller (u : Bool) : Controller (packet d u) := by
  intro i
  rw [packet,if_neg (by unfold atDepth;omega),if_neg (by unfold atDepth;omega)]
  exact Launch.original i

theorem mark (u : Bool) : Mark (packet d u) d := by
  refine ⟨l,by rw [packet,if_pos rfl],?_⟩
  intro i p q
  rw [packet,if_neg (by unfold atDepth;omega),if_neg (by unfold atDepth;omega),seed,
    west _ _ _ (by unfold atDepth;omega)]

theorem ends (u : Bool) : Ends (packet d u) := by
  cases u with
  | true =>
    refine ⟨atDepth (d+1),by unfold atDepth;omega,literal _ _,?_⟩
    intro i h
    unfold atDepth at h
    rw [packet,if_neg (by unfold atDepth;omega),if_neg (by unfold atDepth;omega),seed,
      west _ _ _ (by omega)]
  | false =>
    refine ⟨atDepth d,by unfold atDepth;omega,(mark l _).one,?_⟩
    intro i h
    unfold atDepth at h
    rw [packet,if_neg (by unfold atDepth;omega),seed,west _ _ _ (by omega)]
    split <;> rfl

theorem answer (u : Bool) (n : Nat) :
    comparison (entry (packet d u) (2^(d+1)*n)) d=Use.Range.read d u := by
  have h := controller l u
  have m := mark l u
  rw [(persists h m n).2,computed h m,literal]

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input
