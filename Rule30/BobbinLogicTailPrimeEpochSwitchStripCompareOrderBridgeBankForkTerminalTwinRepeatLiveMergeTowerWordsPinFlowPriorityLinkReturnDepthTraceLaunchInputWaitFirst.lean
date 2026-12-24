import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitPeriod

/-! If the current marker lies at a generated rank, every
intervening launch before the first deeper read has a
specific shallower address, independent of the payload. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait

theorem atOdd (k n : Nat) :
    Mark (entry seed (2^k*(2*n+1))) (depth false false k) := by
  have r := (rank false false k).2.2
  rw [entry,epoch,← Nat.mul_assoc]
  refine ⟨r.pos,odd r n,?_⟩
  intro i l u
  exact (matchEpoch r (2*n+1) _ (by unfold atDepth;omega)).trans
    (west false false _ (by unfold atDepth;omega))

variable {z : Row} {s k : Nat} (h : Controller z)
    (m : Mark (entry z s) (depth false false k))
include h m

theorem lower (i n : Nat) (l : i<k) :
    Mark (entry z (s+2^i*(2*n+1))) (depth false false i) := by
  have g := carried (prefixAt (returnAt h s) m) (8192*(2^i*(2*n+1)))
  have v := atOdd i n
  have q := increase false false l
  rw [joint]
  refine ⟨v.pos,(g _ (by unfold atDepth;omega)).trans v.one,?_⟩
  intro j p r
  exact (g _ (by unfold atDepth;omega)).trans (v.clear j p r)

theorem intervening (n : Nat) (l : 0<n) (u : n<2^k) :
    ∃d : Nat,d<depth false false k ∧ Mark (entry z (s+n)) d := by
  obtain ⟨i,v,e⟩ := factor n l
  have g : i<k := by
    by_cases f : i<k
    · exact f
    have q := Nat.pow_le_pow_right (by decide : 0<2) (show k≤i by omega)
    have b := Nat.mul_le_mul_left (2^i) (show 1≤2*v+1 by omega)
    rw [Nat.mul_one] at b
    omega
  rw [e]
  exact ⟨_,increase false false g,lower h m i v g⟩

theorem noDeeper {n d : Nat} (l : 0<n) (u : n<2^k)
    (a : Mark (entry z (s+n)) d) : d<depth false false k := by
  obtain ⟨e,v,r⟩ := intervening h m n l u
  by_cases f : e<d
  · have q := a.clear e r.pos f
    rw [r.one] at q
    contradiction
  omega

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait
