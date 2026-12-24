import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchDetector

/-! Many launches can be pending at the same physical tick.
They travel on distinct pairs of sites and finish in reverse
order within the selected nested family. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch

def pending (s r : Nat) := ∃t : Nat,Event s t ∧ s≤r ∧ r<s+t

def position (s r : Nat) : Int := ↑s-26-↑(r-s:Nat)

theorem live {s r : Nat} (h : pending s r) :
    Light s ∧ Rule30.run seed r (position s r)=true ∧
      Rule30.run seed r (position s r+1)=true := by
  obtain ⟨t,a,l,g⟩ := h
  have f := a.before (r-s) (by omega)
  rw [high,Bool.and_eq_true,tap,tap,Nat.add_sub_of_le l] at f
  refine ⟨(detect s).mpr a.header,f.1,?_⟩
  rw [show position s r+1=↑s+(-25)-↑(r-s:Nat) by unfold position;omega]
  exact f.2

def prepend (s : Nat) (f : Nat → Nat) : Nat → Nat
  | 0 => s
  | i+1 => f i

theorem overlap {n s t : Nat} (g : Event s t) (h : Nested n s t) :
    ∃r : Nat,∃f : Nat → Nat,s≤r ∧ r<s+t ∧
      (∀i : Nat,i≤n → s≤f i ∧ pending (f i) r) ∧
      (∀i j : Nat,i<j → j≤n → f i<f j) := by
  induction n generalizing s t with
  | zero =>
    have p : 0<t := by
      obtain ⟨k,i,_,rfl⟩ := (classify _ _).mp g
      exact positiveTime _ _ _
    exact ⟨s,fun _ => s,by omega,by omega,
      fun _ _ => (show s≤s ∧ pending s s from ⟨by omega,t,g,by omega,by omega⟩),fun _ _ _ _ => by omega⟩
  | succ n ih =>
    obtain ⟨u,v,l,e,w,p⟩ := h
    obtain ⟨r,f,lo,hi,atTick,incr⟩ := ih e p
    refine ⟨r,prepend s f,by omega,by omega,?_,?_⟩
    · intro i b
      cases i with
      | zero =>
        rw [prepend]
        exact ⟨by omega,t,g,by omega,by omega⟩
      | succ i =>
        rw [prepend]
        have z := atTick i (by omega)
        exact ⟨by omega,z.2⟩
    intro i j a b
    cases j with
    | zero => omega
    | succ j =>
      rw [prepend]
      cases i with
      | zero =>
        rw [prepend]
        have z := (atTick j (by omega)).1
        omega
      | succ i =>
        rw [prepend]
        exact incr i j (by omega) (by omega)

theorem simultaneous (height limit : Nat) :
    ∃r : Nat,∃f : Nat → Nat,limit<r ∧
      (∀i : Nat,i≤height → pending (f i) r) ∧
      ∀i j : Nat,i<j → j≤height → position (f i) r+16384≤position (f j) r := by
  obtain ⟨s,t,l,g,w⟩ := arbitrary height limit
  obtain ⟨r,f,lo,_,h,e⟩ := overlap g w
  refine ⟨r,f,by omega,fun i a => (h i a).2,?_⟩
  intro i j a b
  obtain ⟨_,p,_⟩ := (h i (by omega)).2
  obtain ⟨_,q,t,_⟩ := (h j b).2
  exact separate p q (e i j a b) r t

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch
