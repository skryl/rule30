import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceGate

/-! The prefix register determines the epoch modulo 2^k
and vice versa. This is true for the physical data bits and
also for the gate decisions taken as a separate word. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace

variable {f : Nat → Nat → Bool}

theorem times (h : Binary f) (n k m : Nat) {i : Nat} (l : i<k) :
    f (n+2^k*m) i=f n i := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.mul_succ,← Nat.add_assoc,h.same _ i k l,ih]

theorem reduced (h : Binary f) (n k : Nat) {i : Nat} (l : i<k) :
    f n i=f (n%2^k) i := by
  have g := times h (n%2^k) k (n/2^k) l
  rwa [Nat.mod_add_div] at g

theorem recover (h : Binary f) (m n k : Nat) :
    (∀i : Nat,i<k → f m i=f n i) ↔ m%2^k=n%2^k := by
  constructor
  · intro e
    have vp : 0<2^k := Nat.pow_pos (by decide)
    have g (j : Nat) : j%2^k<0+2^k := by rw [Nat.zero_add];exact Nat.mod_lt j vp
    refine once h 0 k (f n) (Nat.zero_le _) (g m) (Nat.zero_le _) (g n) ?_ ?_
    · exact fun i l => (reduced h m k l).symm.trans (e i l)
    exact fun _ l => (reduced h n k l).symm
  intro e i l
  rw [reduced h m k l,reduced h n k l,e]

theorem selected (h : Binary f) (r : Nat → Nat) (g : ∀i k : Nat,i<k → r i<r k)
    (s k : Nat) (v : Nat → Bool) :
    ∃m : Nat,s≤m ∧ m<s+2^(r k) ∧ ∀i : Nat,i<k → f m (r i)=v i := by
  induction k with
  | zero =>
    have a : 0<2^(r 0) := Nat.pow_pos (by decide)
    exact ⟨s,Nat.le_refl _,by omega,fun _ l => by omega⟩
  | succ k ih =>
    obtain ⟨m,l,u,q⟩ := ih
    have a : 2^(r k+1)≤2^(r (k+1)) :=
      Nat.pow_le_pow_right (by decide) (g k _ (by omega))
    rw [Nat.pow_succ,Nat.mul_two] at a
    by_cases e : f m (r k)=v k
    · refine ⟨m,l,by omega,?_⟩
      intro i y
      by_cases b : i=k
      · subst i;exact e
      exact q i (by omega)
    refine ⟨m+2^(r k),by omega,by omega,?_⟩
    intro i y
    by_cases b : i=k
    · subst i;rw [h.flip]
      have z : ∀p w : Bool,¬p=w → (!p)=w := by decide
      exact z _ _ e
    rw [h.same _ _ _ (g i k (by omega)),q i (by omega)]

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace
