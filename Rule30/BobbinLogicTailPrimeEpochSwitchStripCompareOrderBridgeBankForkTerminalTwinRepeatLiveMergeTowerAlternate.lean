import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerPair

/-! No special choice of the actual block is needed. Every
mature block can be compared to another block one or three
lengths later on that same orbit. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower
open Carrier (ray Agree)

def partner (x : Row) (p n s t : Nat) :=
  Pair x p n s t (get x p s (n+1)) ∨ Pair x p n t s (get x p s (n+1))

variable {x : Row} {p n s t : Nat}

theorem alternate (h : Base x p) (a : age x p (n+1)≤s) :
    ∃k : Nat,(k=1 ∨ k=3) ∧ partner x p n s (atBlock p s n k) := by
  have b := Nat.le_trans (mature h (Nat.le_succ n)) a
  obtain ⟨k,l,f,g⟩ := both h a (!get x p s n) (get x p s (n+1))
  have d : get x p s n≠get x p (atBlock p s n k) n := by
    rw [f]
    exact (show ∀z : Bool,z≠(!z) by decide) _
  have u : k=1 ∨ k=3 := by
    have r : k≠0 := by intro e;rw [e,atBlock,Nat.mul_zero,Nat.add_zero] at d;exact d rfl
    have z : k≠2 := by
      intro e
      rw [show k=0+2 by omega,two,atBlock,Nat.mul_zero,Nat.add_zero,
        earlier h (Nat.lt_succ_self n) a] at d
      exact d rfl
    omega
  have c : command x p s n≠command x p (atBlock p s n k) n := by
    rw [responds h a k,f]
    exact (show ∀r w : Bool,r≠(r ^^ (w ^^ !w)) by decide) _ _
  have v := common h b k
  have w := Nat.le_trans a (after p s n k)
  refine ⟨k,u,?_⟩
  cases e : get x p s n with
  | false =>
    left
    rw [e] at f
    exact ⟨a,w,(fun i r => (v i r).symm),e,f,rfl,g,c⟩
  | true =>
    right
    rw [e] at f
    exact ⟨w,a,v,f,e,g,rfl,Ne.symm c⟩

theorem partner.different (r : partner x p n s t) (h : Base x p) (u : Nat) :
    get x p (s+u) n≠get x p (t+u) n := by
  rcases r with r|r
  · rw [r.held h u]
    exact (show ∀b : Bool,(!b)≠b by decide) _
  rw [r.held h u]
  exact (show ∀b : Bool,b≠(!b) by decide) _

theorem partner.answer (r : partner x p n s t) :
    get x p (s+width p n) (n+1)≠get x p (t+width p n) (n+1) := by
  rcases r with r|r
  · exact r.answer
  exact Ne.symm r.answer

theorem partner.split (r : partner x p n s t) :
    ∃u : Nat,u<width p n ∧ (∀w,w≤u → agrees x p n s t w) ∧
      ¬agrees x p n s t (u+1) := by
  rcases r with r|r
  · exact r.hit
  obtain ⟨u,l,f,g⟩ := r.hit
  exact ⟨u,l,(fun w b => (f w b).symm),fun e => g e.symm⟩

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower
