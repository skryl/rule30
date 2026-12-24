import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotVisits

/-! The bit immediately following any marker and the
comparison computed from it are changed by the same
fixed XOR on every return to this address. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot

def update (d k : Nat) := entry (packet d false) (2^k) (atDepth (d+1))

variable {z : Row} {d k : Nat}

theorem payload (h : Controller z) (m : Mark z d) (k : Nat) :
    entry z (2^k) (atDepth (d+1))=(z (atDepth (d+1)) ^^ update d k) := by
  have f := mark m.pos false
  have g := prefixAt h m
  have v := prefixAt (controller m.pos false) f
  have a : Match z (packet d false) (atDepth (d+1)) := by
    intro i l
    by_cases q : atDepth d<i
    · exact (g i q).trans (v i q).symm
    rw [show i=atDepth d by unfold atDepth at *;omega,m.one,f.one]
  have q := edge a (period k)
  rw [literal] at q
  rw [update]
  change Bridge.east z (period k) _=(_ ^^ Bridge.east _ (period k) _)
  rw [q,Bool.xor_false,Bool.xor_comm]

theorem comparisonAt (h : Controller z) (m : Mark z d) (l : d<rankDepth k) :
    comparison (entry z (2^k)) d=(comparison z d ^^ update d k) := by
  have f := edge (restore h m l) (lag d+1)
  rw [payload h m k] at f
  have b : ∀a b : Bool,((a ^^ b) ^^ a)=b := by decide
  rw [b] at f
  exact f

theorem successiveGate (h : Controller z) (m : Mark z d) (a : Next d k) (n : Nat) :
    comparison (entry z (2^k*(n+1))) d=
      (comparison (entry z (2^k*n)) d ^^ update d k) := by
  rw [Nat.mul_succ,← Orbit.sum]
  exact comparisonAt (returnAt h _) (returns h m a.more n) a.more

theorem gate (h : Controller z) (m : Mark z d) (a : Next d k) (n : Nat) :
    comparison (entry z (2^k*n)) d=
      (comparison z d ^^ (update d k && decide (n%2=1))) := by
  induction n with
  | zero => simp [entry,epoch,Bridge.zero]
  | succ n ih =>
    rw [successiveGate h m a,ih]
    have e : decide ((n+1)%2=1)=(!decide (n%2=1)) := by
      by_cases v : n%2=1
      · rw [decide_eq_true v,decide_eq_false (by omega)];rfl
      rw [decide_eq_false v,decide_eq_true (by omega)];rfl
    rw [e]
    cases comparison z d <;> cases update d k <;> cases decide (n%2=1) <;> decide

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot
