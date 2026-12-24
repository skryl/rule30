import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlot

/-! Every read address has an exact return schedule.
The gap is the power of two determined by the first
strictly larger generated depth. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot

variable {z : Row} {d k i : Nat}

theorem lowAt (h : Controller z) (m : Mark z d)
    (l : rankDepth i<d) (n : Nat) :
    Mark (entry z (2^i*(2*n+1))) (rankDepth i) := by
  have g := carried (prefixAt h m) (8192*(2^i*(2*n+1)))
  have v : Mark (entry seed (2^i*(2*n+1))) (rankDepth i) := atOdd i n
  refine ⟨v.pos,(g _ (by unfold atDepth;omega)).trans v.one,?_⟩
  exact fun j p r => (g _ (by unfold atDepth;omega)).trans (v.clear j p r)

theorem skip (h : Controller z) (m : Mark z (rankDepth i)) (n : Nat) :
    Clear (entry z (2^i*(2*n+1))) (rankDepth i) := by
  have g := returns h m (follows i).more n
  have r := (rank false false i).2.2
  rw [show 2^i*(2*n+1)=2^(i+1)*n+2^i by
    rw [Nat.mul_add,Nat.mul_one,Nat.pow_succ,Nat.mul_assoc],Input.add]
  exact fun j l u => cleared (returnAt h _) g r j l u

theorem off (h : Controller z) (m : Mark z d) (l : rankDepth i≤d)
    (n : Nat) : ¬Mark (entry z (2^i*(2*n+1))) d := by
  intro g
  by_cases a : rankDepth i=d
  · subst d
    have u := skip h m n _ g.pos (Nat.le_refl _)
    rw [g.one] at u
    contradiction
  exact a (distinct (lowAt h m (by omega) n) g)

theorem schedule (h : Controller z) (m : Mark z d) (a : Next d k) (n : Nat) :
    Mark (entry z n) d ↔ ∃j : Nat,n=2^k*j := by
  constructor
  · intro r
    by_cases g : 0<n
    · obtain ⟨i,j,e⟩ := factor n g
      by_cases l : i<k
      · rw [e] at r
        exact False.elim (off h m (a.prior _ l) j r)
      refine ⟨2^(i-k)*(2*j+1),?_⟩
      rw [← Nat.mul_assoc,← Nat.pow_add,Nat.add_sub_of_le (by omega)]
      exact e
    exact ⟨0,by omega⟩
  rintro ⟨j,rfl⟩
  exact returns h m a.more j

theorem successive (h : Controller z) {s : Nat} (m : Mark (entry z s) d)
    (a : Next d k) (n : Nat) :
    Mark (entry z (s+n)) d ↔ ∃j : Nat,n=2^k*j := by
  rw [← Orbit.sum]
  exact schedule (returnAt h s) m a n

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot
