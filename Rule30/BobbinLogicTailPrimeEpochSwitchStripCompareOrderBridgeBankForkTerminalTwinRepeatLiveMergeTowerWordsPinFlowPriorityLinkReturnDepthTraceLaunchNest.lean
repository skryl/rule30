import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchWrite

/-! Arbitrarily many read intervals can be nested.
The later read finishes both writes before the earlier
one encounters its marker. The intervals occur on one orbit. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch

def Nested : Nat → Nat → Nat → Prop
  | 0,_,_ => True
  | n+1,s,t => ∃u v : Nat,s<u ∧ Event u v ∧ u+v+2<s+t ∧ Nested n u v

theorem child {j k : Nat} (h : j<k) (n : Nat) :
    ∃m : Nat,beginAt j m=beginAt k n+period j := by
  let w := 2^(k-(j+1))
  have p : period k=period j*(2*w) := by
    unfold period w
    rw [Nat.mul_assoc,← Nat.mul_assoc (2^j) 2,← Nat.pow_succ,← Nat.pow_add,
      show j+1+(k-(j+1))=k by omega]
  refine ⟨w*(2*n+1),?_⟩
  rw [beginAt,beginAt,p,Nat.mul_add (period j) _ 1,Nat.mul_one,
    Nat.mul_assoc (period j) (2*w),Nat.mul_assoc 2 w]

theorem nesting (n : Nat) :
    ∃k : Nat,∀i : Nat,Nested n (beginAt k i) (duration k) := by
  induction n with
  | zero => exact ⟨0,fun _ => trivial⟩
  | succ n ih =>
    obtain ⟨j,g⟩ := ih
    let k := 2*(period j+duration j+2)+j+1
    have p : j<k := by unfold k;omega
    have l : period j+duration j+2<duration k := by
      have h := (rank false false k).1
      change period j+duration j+2<(depth false false k+1)/2
      unfold k at *
      omega
    refine ⟨k,?_⟩
    intro i
    obtain ⟨m,r⟩ := child p i
    have h := positive j
    exact ⟨_,_,by omega,first j m,by omega,g m⟩

theorem arbitrary (height limit : Nat) :
    ∃s t : Nat,limit<s ∧ Event s t ∧ Nested height s t := by
  obtain ⟨k,g⟩ := nesting height
  refine ⟨_,_,?_,first k limit,g limit⟩
  have f : 1≤period k := positive k
  have h := Nat.mul_le_mul_right (2*limit+1) f
  unfold beginAt
  omega

theorem separate {s t u v : Nat} (a : Event s t) (b : Event u v)
    (l : s<u) (r : Nat) (h : u≤r) :
    let firstSite : Int := ↑s-26-↑(r-s:Nat)
    let nextSite : Int := ↑u-26-↑(r-u:Nat)
    firstSite+16384≤nextSite := by
  obtain ⟨m,g⟩ := (exactly s).mp a.header
  obtain ⟨n,f⟩ := (exactly u).mp b.header
  dsimp only
  omega

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch
