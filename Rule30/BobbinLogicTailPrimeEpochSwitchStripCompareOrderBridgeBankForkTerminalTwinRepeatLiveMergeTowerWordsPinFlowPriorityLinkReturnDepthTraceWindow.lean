import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceContinue

/-! Reading both adjacent sites on every tick has an exact
description. Through time T the raw traces distinguish
exactly the low k digits of the starting epoch number.
Here k counts the ranks whose marker reaches by time T. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace

def width (a b : Bool) (t : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => if depth a b k≤2*t then k+1 else width a b t k

def count (a b : Bool) (t : Nat) := width a b t (2*t)

def Both (a b : Bool) (s m t : Nat) :=
  ∀j : Nat,j≤t →
    sample a b s j (-26)=sample a b m j (-26) ∧
    sample a b s j (-25)=sample a b m j (-25)

theorem bounds (a b : Bool) (t n : Nat) :
    let k := width a b t n
    k≤n ∧ (∀i : Nat,i<k → depth a b i≤2*t) ∧ (k<n → 2*t<depth a b k) := by
  induction n with
  | zero => simp [width]
  | succ n ih =>
    obtain ⟨l,g,h⟩ := ih
    rw [width]
    split
    next p =>
      refine ⟨Nat.le_refl _,?_,by omega⟩
      intro i r
      by_cases f : i=n
      · subst i;exact p
      have e := increase a b (i:=i) (k:=n) (by omega)
      omega
    next p =>
      refine ⟨by omega,g,?_⟩
      intro _
      by_cases f : width a b t n=n
      · rw [f];omega
      exact h (by omega)

theorem cut (a b : Bool) (t : Nat) :
    (∀i : Nat,i<count a b t → time a b i≤t) ∧ 2*t<depth a b (count a b t) := by
  obtain ⟨l,g,h⟩ := bounds a b t (2*t)
  unfold count
  constructor
  · intro i p
    have e := g i p
    unfold time lag
    omega
  by_cases f : width a b t (2*t)=2*t
  · rw [f];exact (rank a b _).1
  exact h (by omega)

theorem repeatAt (a b : Bool) (s t m : Nat) :
    Common a b s (s+2^(count a b t)*m) 0 t := by
  induction m with
  | zero => rw [Nat.mul_zero,Nat.add_zero];exact fun _ _ _ _ => rfl
  | succ m ih =>
    intro i l j g
    have e := (cut a b t).2
    rw [Nat.mul_succ,← Nat.add_assoc]
    exact (common a b _ _ _ _ (by unfold atDepth;omega)).trans (ih i l j g)

theorem normal (a b : Bool) (s t : Nat) :
    Common a b (s%2^(count a b t)) s 0 t := by
  have h := repeatAt a b (s%2^(count a b t)) t (s/2^(count a b t))
  rwa [Nat.mod_add_div] at h

theorem window (a b : Bool) (s m t : Nat) :
    Both a b s m t ↔ s%2^(count a b t)=m%2^(count a b t) := by
  constructor
  · intro h
    apply (recover (values a b) s m _).mp
    intro i l
    obtain ⟨f,g⟩ := h _ ((cut a b t).1 i l)
    unfold digit site
    rcases near (depth a b i) with e|e
    · rw [e,f]
    rw [e,g]
  intro h j l
  have e := normal a b s t
  rw [h] at e
  have g := normal a b m t
  exact ⟨(e j l _ (by decide)).trans (g j l _ (by decide)).symm,
    (e j l _ (by decide)).trans (g j l _ (by decide)).symm⟩

theorem unbounded (a b : Bool) (k : Nat) : k<count a b (time a b k) := by
  have g := (cut a b (time a b k)).2
  by_cases h : k<count a b (time a b k)
  · exact h
  have e : depth a b (count a b (time a b k))≤depth a b k := by
    by_cases l : count a b (time a b k)=k
    · rw [l];exact Nat.le_refl _
    exact Nat.le_of_lt (increase a b (by omega))
  have f : depth a b k≤2*time a b k := by unfold time lag;omega
  omega

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace
