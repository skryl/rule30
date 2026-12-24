import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitOrbitGate

/-! Partition every possible address by the first generated
depth that is strictly larger. This does not assume that
the current read lies at a generated depth. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot

def rankDepth (k : Nat) := depth false false k

structure Next (d k : Nat) : Prop where
  more : d<rankDepth k
  prior : ∀i : Nat,i<k → rankDepth i≤d

def Missing (d : Nat) := ∀i : Nat,rankDepth i≠d

variable {d k i : Nat} {z : Row}

theorem seek (l : d<rankDepth k) : ∃j : Nat,Next d j := by
  induction k with
  | zero => exact ⟨0,l,fun _ v => by omega⟩
  | succ k ih =>
    by_cases f : d<rankDepth k
    · exact ih f
    refine ⟨k+1,l,fun i v => ?_⟩
    by_cases g : i=k
    · subst i;omega
    have a : rankDepth i<rankDepth k := increase false false (by omega)
    omega

theorem existsNext (d : Nat) : ∃k : Nat,Next d k :=
  seek (k:=d) (rank false false d).1

theorem follows (i : Nat) : Next (rankDepth i) (i+1) := by
  refine ⟨step false false i,fun j l => ?_⟩
  by_cases g : j=i
  · subst j;exact Nat.le_refl _
  exact Nat.le_of_lt (increase false false (by omega))

theorem distinct {e : Nat} (g : Mark z d) (f : Mark z e) : d=e := by
  by_cases l : d<e
  · have m := f.clear _ g.pos l
    rw [g.one] at m
    contradiction
  by_cases l : e<d
  · have m := g.clear _ f.pos l
    rw [f.one] at m
    contradiction
  omega

theorem restore (h : Controller z) (m : Mark z d) (l : d<rankDepth k) :
    Orbit.Prefix (entry z (2^k)) z d := by
  have a := prefixAt h m
  have b := (rank false false k).2.2.still
  intro i r
  by_cases v : atDepth d<i
  · exact (carried a (period k) _ v).trans
      ((b i (by unfold rankDepth at l;unfold atDepth at v ⊢;omega)).trans (a i v).symm)
  rw [show i=atDepth d by unfold atDepth at *;omega]
  change Bridge.east z (period k) _=_
  rw [edge a,seed,b _ (by unfold rankDepth at l;unfold atDepth;omega)]
  cases z (atDepth d) <;> cases program false false (atDepth d) <;> decide

theorem cycle (h : Controller z) (m : Mark z d) (l : d<rankDepth k) (n : Nat) :
    Orbit.Prefix (entry z (2^k*n)) z d := by
  rw [entry,epoch,← Nat.mul_assoc]
  exact scale (restore h m l) n

theorem returns (h : Controller z) (m : Mark z d) (l : d<rankDepth k) (n : Nat) :
    Mark (entry z (2^k*n)) d := by
  have a := cycle h m l n
  refine ⟨m.pos,(a _ (by unfold atDepth;omega)).trans m.one,?_⟩
  exact fun i u v => (a _ (by unfold atDepth;omega)).trans (m.clear i u v)

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot
