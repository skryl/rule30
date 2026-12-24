import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunch

/-! Every positive return of the header starts a read.
The first departure from a high pair ends it. The definition
uses neither a rank nor a prescribed deadline. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch

def tap (s t : Nat) (j : Int) := Rule30.run seed (s+t) (↑s+j-↑t)

def high (s t : Nat) := tap s t (-26) && tap s t (-25)

structure Event (s t : Nat) : Prop where
  start : 0<s
  header : Header s
  before : ∀u : Nat,u<t → high s u=true
  low : high s t=false

def beginAt (k n : Nat) := period k*(2*n+1)

def duration (k : Nat) := time false false k

theorem first (k n : Nat) : Event (beginAt k n) (duration k) := by
  have r := (rank false false k).2.2
  refine ⟨Nat.mul_pos (positive k) (by omega),?_,?_,?_⟩
  · unfold beginAt period
    rw [Nat.mul_assoc]
    exact every _
  · intro u l
    exact (monitorAt seed (period k) (2*n+1) u).trans (prior r _ l)
  exact (monitorAt seed (period k) (2*n+1) (duration k)).trans (alert r n)

theorem blank (t : Nat) : high 0 t=true := by
  have h := trace false false t
  simp only [high,tap,Nat.zero_add,Int.natCast_zero,Int.zero_add,seed]
  simp only [Carrier.ray] at h
  rw [h.1,h.2];rfl

theorem unique {s t u : Nat} (a : Event s t) (b : Event s u) : t=u := by
  by_cases h : t<u
  · have f := b.before t h
    rw [a.low] at f;contradiction
  by_cases g : u<t
  · have f := a.before u g
    rw [b.low] at f;contradiction
  omega

theorem start {s : Nat} (g : 0<s) (h : Header s) : ∃k n : Nat,s=beginAt k n := by
  obtain ⟨i,e⟩ := (exactly s).mp h
  obtain ⟨k,n,v⟩ := factor i (by omega)
  exact ⟨k,n,by rw [e,v,beginAt,period,Nat.mul_assoc]⟩

theorem finish {s : Nat} (g : 0<s) (h : Header s) : ∃t : Nat,Event s t := by
  obtain ⟨k,n,rfl⟩ := start g h
  exact ⟨_,first k n⟩

theorem classify (s t : Nat) :
    Event s t ↔ ∃k n : Nat,s=beginAt k n ∧ t=duration k := by
  constructor
  · intro h
    obtain ⟨k,n,rfl⟩ := start h.start h.header
    exact ⟨k,n,rfl,unique h (first k n)⟩
  rintro ⟨k,n,rfl,rfl⟩
  exact first k n

theorem late (limit : Nat) :
    ∃s t : Nat,limit<s ∧ limit<t ∧ Event s t := by
  have l := (rank false false (2*limit)).1
  have h := (rank false false (2*limit)).2.1
  refine ⟨_,_,?_,?_,first (2*limit) 0⟩
  · rw [beginAt,show 2*0+1=1 by decide,Nat.mul_one];omega
  unfold duration time lag;omega

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch
