import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceShift

/-! The observed values and the actual hold/flip decisions
both realize every finite word in every block of 2^n visits.
The two word families are considered separately. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace

structure Binary (f : Nat → Nat → Bool) : Prop where
  flip : ∀n k : Nat,f (n+2^k) k=(!f n k)
  same : ∀n i k : Nat,i<k → f (n+2^k) i=f n i

theorem lower (a b : Bool) (n : Nat) {i k : Nat} (l : i<k) :
    digit a b (n+2^k) i=digit a b n i ∧ toggle a b (n+2^k) i=toggle a b n i := by
  have g := increase a b l
  have r := arrival a b i
  have e : atDepth (depth a b k)<atDepth (depth a b i) := by unfold atDepth;omega
  have h : digit a b (n+2^k) i=digit a b n i :=
    common a b n k _ _ (by omega)
  have v := positiveTime a b i
  have s : previous a b (n+2^k) i 1=previous a b n i 1 :=
    common a b n k _ _ (by omega)
  exact ⟨h,by rw [toggle,toggle,h,s]⟩

theorem values (a b : Bool) : Binary (digit a b) :=
  ⟨flipDigit a b,fun n _ _ h => (lower a b n h).1⟩

theorem decisions (a b : Bool) : Binary (toggle a b) :=
  ⟨flipToggle a b,fun n _ _ h => (lower a b n h).2⟩

def Word (f : Nat → Nat → Bool) (m k : Nat) (v : Nat → Bool) :=
  ∀i : Nat,i<k → f m i=v i

variable {f : Nat → Nat → Bool}

theorem every (h : Binary f) (s k : Nat) (v : Nat → Bool) :
    ∃m : Nat,s≤m ∧ m<s+2^k ∧ Word f m k v := by
  induction k with
  | zero => exact ⟨s,Nat.le_refl _,by simp,fun _ l => by omega⟩
  | succ k ih =>
    obtain ⟨m,l,r,g⟩ := ih
    rw [Nat.pow_succ,Nat.mul_two]
    by_cases e : f m k=v k
    · refine ⟨m,l,by omega,?_⟩
      intro i q
      by_cases a : i=k
      · subst i;exact e
      exact g i (by omega)
    refine ⟨m+2^k,by omega,by omega,?_⟩
    intro i q
    by_cases a : i=k
    · subst i
      rw [h.flip]
      have b : ∀x y : Bool,¬x=y → (!x)=y := by decide
      exact b _ _ e
    rw [h.same m i k (by omega),g i (by omega)]

theorem once (h : Binary f) (s k : Nat) (v : Nat → Bool)
    {m n : Nat} (l : s≤m) (r : m<s+2^k) (u : s≤n) (t : n<s+2^k)
    (a : Word f m k v) (b : Word f n k v) : m=n := by
  induction k generalizing m n with
  | zero => rw [Nat.pow_zero] at r;omega
  | succ k ih =>
    rw [Nat.pow_succ,Nat.mul_two] at r t
    have project {j : Nat} (w : Word f j (k+1) v) : Word f j k v :=
      fun i p => w i (by omega)
    have back {j : Nat} (g : s+2^k≤j) (w : Word f j (k+1) v) :
        Word f (j-2^k) k v := by
      intro i p
      rw [← h.same _ i k p,Nat.sub_add_cancel (by omega)]
      exact w i (by omega)
    have separate {i j : Nat} (gi : s≤i) (ri : i<s+2^k)
        (gj : s+2^k≤j) (rj : j<s+(2^k+2^k))
        (p : Word f i (k+1) v) (q : Word f j (k+1) v) : False := by
      have e := ih gi ri (by omega : s≤j-2^k) (by omega) (project p) (back gj q)
      have c := q k (by omega)
      rw [show j=i+2^k by omega,h.flip,p k (by omega)] at c
      cases g : v k <;> rw [g] at c <;> contradiction
    by_cases i : m<s+2^k
    · by_cases j : n<s+2^k
      · exact ih l i u j (project a) (project b)
      exact False.elim (separate l i (by omega) t a b)
    by_cases j : n<s+2^k
    · exact False.elim (separate u j (by omega) r b a)
    have e := ih (by omega : s≤m-2^k) (by omega)
      (by omega : s≤n-2^k) (by omega) (back (by omega) a) (back (by omega) b)
    omega

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace
