import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceWindow
import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthUseRangeBranch

/-! The detector for a new read is a fixed 39-cell word at
the right edge. Its occurrences there are exactly the
multiples of 8192 ticks. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch

def seed := program false false

def Header (t : Nat) :=
  ∀i : Nat,i<39 → Rule30.run seed t (↑t-26+↑i)=seed (-26+↑i)

theorem original : Ready seed false false true := loaded false false

theorem right (t : Nat) : Rule30.run seed t (↑t+12)=true ∧
    ∀i : Int,↑t+12<i → Rule30.run seed t i=false := by
  have h : Bridge.east seed t 12=true ∧ ∀i : Int,12<i → Bridge.east seed t i=false := by
    induction t with
    | zero =>
      rw [Bridge.zero]
      exact ⟨(original 38).trans (by decide +kernel),fixed original⟩
    | succ t ih =>
      obtain ⟨v,g⟩ := ih
      constructor
      · rw [Bridge.stepEast,v,g _ (by decide),g _ (by decide)];rfl
      intro i l
      rw [Bridge.stepEast,g i l,g _ (by omega),g _ (by omega)];rfl
  rw [← Bridge.site]
  refine ⟨h.1,?_⟩
  intro i l
  have g := h.2 (i-↑t) (by omega)
  rwa [Bridge.site,show ↑t+(i-↑t)=i by omega] at g

theorem header (t : Nat) : Header t ↔ Fix seed t (-27) := by
  constructor
  · intro h i l
    rw [Bridge.site]
    by_cases q : 12<i
    · rw [(right t).2 _ (by omega),fixed original _ q]
    have g := h (i+26).toNat (by omega)
    rwa [show ↑t-26+↑(i+26).toNat=↑t+i by omega,
      show -26+↑(i+26).toNat=i by omega] at g
  intro h i _
  rw [show ↑t-26+↑i=↑t+(-26+↑i) by omega,← Bridge.site,h _ (by omega)]

theorem factor (n : Nat) (l : 0<n) : ∃k m : Nat,n=2^k*(2*m+1) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases f : n%2=1
    · exact ⟨0,n/2,by rw [Nat.pow_zero,Nat.one_mul];omega⟩
    obtain ⟨k,m,e⟩ := ih (n/2) (by omega) (by omega)
    refine ⟨k+1,m,?_⟩
    rw [Nat.pow_succ,Nat.mul_comm (2^k),Nat.mul_assoc,← e]
    omega

theorem every (n : Nat) : Header (8192*n) :=
  (header _).mpr (scale (initial original) n)

theorem half (m : Nat) : ¬Header (4096*(2*m+1)) := by
  intro h
  have g := (header _).mp h (-26) (by decide)
  rw [data original] at g
  have e := data (cycles original (2*m+1))
  have a : state false false true (2*m)=true := by
    clear e g h
    induction m with
    | zero => rfl
    | succ m ih => rw [show 2*(m+1)=2*m+1+1 by omega,state,state,ih];rfl
  rw [state,a,g] at e
  exact Bool.noConfusion (show true=false from e)

theorem exactly (t : Nat) : Header t ↔ ∃n : Nat,t=8192*n := by
  constructor
  · intro h
    by_cases q : t=0
    · exact ⟨0,q⟩
    obtain ⟨k,m,f⟩ := factor t (by omega)
    by_cases l : 13≤k
    · refine ⟨2^(k-13)*(2*m+1),?_⟩
      rw [f,← Nat.mul_assoc,show 8192=2^13 by decide,← Nat.pow_add,
        show 13+(k-13)=k by omega]
    have g := scale ((header t).mp h) (2^(12-k))
    rw [f,Nat.mul_right_comm,← Nat.pow_add,show k+(12-k)=12 by omega] at g
    exact False.elim (half m ((header _).mpr g))
  rintro ⟨n,rfl⟩
  exact every n

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch
