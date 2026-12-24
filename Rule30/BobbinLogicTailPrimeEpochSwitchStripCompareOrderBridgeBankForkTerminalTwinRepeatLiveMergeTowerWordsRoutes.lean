import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsSingle

/-! The same two observations which witness a single-tick
write at an arbitrarily high rank also use opposite near/far
routes, with all other observed ranks equal at the write. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words
open Carrier (ray Agree)
open Rule30.WriteChain.Bank.Degree (Word)

theorem gate {x : Row} {p u i j : Nat} (h : Base x p)
    (a : get x p (u+p*i) 0≠get x p (u+p*j) 0) :
    get x p (p*j) 0=(!get x p (p*i) 0) := by
  apply (show ∀a b : Bool,b≠a → a=(!b) by decide) _ _
  intro e
  have b (k : Nat) : Agree (-1) (ray x (p*k)) (ray x 0) := by
    have f := h.west.times k
    rw [Clock.Returns,Nat.zero_add] at f
    exact f
  have v : Agree 0 (ray x (p*i)) (ray x (p*j)) := by
    intro z l
    by_cases w : z=0
    · subst z
      exact e
    exact (b i _ (by omega)).trans (b j _ (by omega)).symm
  apply a
  rw [Nat.add_comm u,Nat.add_comm u,get,get,Carrier.add,Carrier.add]
  exact v.after _ _ (by rw [rank];decide)

def reaches (x : Row) (n u : Nat) :=
  let y := origin x
  ∀m : Nat,n<m → ∀z : Word,∀b : Nat,
    ∃i k : Nat,b<i ∧ b<k ∧
      direct y half m n 0 z (u+half*i) (u+half*k) ∧
      route x i (get y half (half*i) 0) ∧
      route x k (!get y half (half*i) 0)

variable (a b c d : Bool) (e : Row)

theorem reach {n u : Nat} (l : 0<n) (g : full (outlet a b c d e) half n u) :
    reaches (four a b c d e) n u := by
  intro m r z t
  have h := base a b c d e
  obtain ⟨i,k,f,w,v⟩ := remote h g l r z t
  have z := physicalRoute a b c d e k (by omega)
  rw [gate h v.1.flipped] at z
  exact ⟨i,k,f,w,v,physicalRoute _ _ _ _ _ i (by omega),z⟩

theorem everyTarget (n : Nat) (l : 0<n) :
    ∃u : Nat,u<half ∧ reaches (four a b c d e) n u := by
  obtain ⟨u,h,v⟩ := everyRank (base a b c d e) n
  exact ⟨u,h,reach _ _ _ _ _ l v⟩

theorem unbounded :
    ∃u : Nat,u<half ∧ ∀k : Nat,∃n : Nat,k<n ∧
      229338<58287+rank (outlet a b c d e) half n ∧ reaches (four a b c d e) n u := by
  obtain ⟨u,h,f⟩ := common (base a b c d e)
  refine ⟨u,h,?_⟩
  intro k
  obtain ⟨n,l,v⟩ := f (k+1)
  refine ⟨n,l,?_,reach _ _ _ _ _ (by omega) v⟩
  cases n with
  | zero => omega
  | succ n => exact beyond _ _ _ _ _ n

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words
