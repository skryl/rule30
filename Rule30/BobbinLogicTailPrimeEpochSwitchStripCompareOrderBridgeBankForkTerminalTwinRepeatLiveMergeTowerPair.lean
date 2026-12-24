import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerPulse

/-! Two blocks on the same orbit can share the complete prefix
below the sender and the old receiver, while receiving opposite
commands. The sender remains opposite throughout the comparison. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower
open Carrier (ray Agree)

structure Pair (x : Row) (p n s t : Nat) (e : Bool) : Prop where
  first : age x p (n+1)≤s
  second : age x p (n+1)≤t
  lower : Agree (↑(rank x p n)-1) (ray x s) (ray x t)
  off : get x p s n=false
  on : get x p t n=true
  left : get x p s (n+1)=e
  right : get x p t (n+1)=e
  different : command x p s n≠command x p t n

variable {x : Row} {p n s t : Nat} {e : Bool}

theorem paired (h : Base x p) (a : age x p (n+1)≤s) (e : Bool) :
    ∃i j : Nat,i<4 ∧ j<4 ∧ Pair x p n (atBlock p s n i) (atBlock p s n j) e := by
  obtain ⟨i,l,f,u⟩ := both h a false e
  obtain ⟨j,r,g,v⟩ := both h a true e
  have k := Nat.le_trans (mature h (Nat.le_succ n)) a
  refine ⟨i,j,l,r,Nat.le_trans a (after _ _ _ _),Nat.le_trans a (after _ _ _ _),
    ?_,f,g,u,v,?_⟩
  · exact fun z w => (common h k i z w).trans (common h k j z w).symm
  rw [responds h a i,responds h a j,f,g]
  exact (show ∀u v : Bool,(u ^^ (v ^^ false))≠(u ^^ (v ^^ true)) by decide) _ _

theorem Pair.held (r : Pair x p n s t e) (h : Base x p) (u : Nat) :
    get x p (s+u) n=(!get x p (t+u) n) := by
  have a := mature h (Nat.le_succ n)
  have b := Nat.le_trans a r.first
  have c := Nat.le_trans a r.second
  induction u with
  | zero => rw [Nat.add_zero,Nat.add_zero,r.off,r.on];rfl
  | succ u ih =>
    have f := r.lower.after u (↑(rank x p n)-2) (by omega)
    rw [←Carrier.add,←Carrier.add] at f
    rw [←Nat.add_assoc,←Nat.add_assoc,physical h n (by omega),physical h n (by omega),f,ih]
    exact (show ∀u v : Bool,(u ^^ !v)=(!(u ^^ v)) by decide) _ _

theorem Pair.answer (r : Pair x p n s t e) :
    get x p (s+width p n) (n+1)≠get x p (t+width p n) (n+1) := by
  rw [write,write x p t n,r.left,r.right]
  exact fun z => r.different (Bool.xor_left_inj.mp z)

def agrees (x : Row) (p n s t u : Nat) :=
  get x p (s+u) (n+1)=get x p (t+u) (n+1)

theorem Pair.hit (r : Pair x p n s t e) :
    ∃u : Nat,u<width p n ∧ (∀w,w≤u → agrees x p n s t w) ∧
      ¬agrees x p n s t (u+1) := by
  suffices g : ∀m : Nat,(∀w,w≤m → agrees x p n s t w) ∨
      ∃u : Nat,u<m ∧ (∀w,w≤u → agrees x p n s t w) ∧ ¬agrees x p n s t (u+1) from
    (g _).resolve_left (fun h => r.answer (h _ (Nat.le_refl _)))
  intro m
  induction m with
  | zero =>
    left
    intro w h
    rw [agrees,show w=0 by omega]
    exact r.left.trans r.right.symm
  | succ m ih =>
    rcases ih with a|⟨u,l,b,d⟩
    · by_cases b : agrees x p n s t (m+1)
      · left
        intro w l
        rcases Nat.eq_or_lt_of_le l with rfl|f
        · exact b
        exact a _ (by omega)
      exact Or.inr ⟨m,by omega,a,b⟩
    exact Or.inr ⟨u,by omega,b,d⟩

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower
