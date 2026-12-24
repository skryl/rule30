import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderAction

/-! Any delayed comparison moves two rays per five ticks, up to a
bounded error. Starting far enough into the generated word forces
two consecutive passes before the compared bit can approach the lead. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Wake

theorem twoSteps {r : Nat → Int} {B s d : Nat}
    (up : ∀t,r t≤r (t+1)) (lim : ∀t,r t≤2*↑(t/5:Nat)+↑B)
    (deep : 2*↑(s/5:Nat)+↑d+2<r s) :
    ∃t,s≤t ∧ t≤s+10*(B+4) ∧ 2*↑(t/5:Nat)+↑d<r t ∧
      r t=r (t+1) ∧ r (t+1)=r (t+2) := by
  apply Classical.byContradiction
  intro no
  have go (n : Nat) (l : n≤5*(B+4)) : r s+↑n≤r (s+2*n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have g := ih (by omega)
      let t := s+2*n
      have a := up t
      have b : r (t+1)≤r (t+2) := up (t+1)
      have far : 2*↑(t/5:Nat)+↑d<r t := by unfold t;omega
      have u : r t<r (t+2) := by
        apply Int.lt_of_not_ge
        intro e
        exact no ⟨t,by unfold t;omega,by unfold t;omega,far,by omega,by omega⟩
      rw [show s+2*(n+1)=t+2 by unfold t;omega]
      unfold t at u ⊢
      omega
  have a := go (5*(B+4)) (Nat.le_refl _)
  have b := lim (s+2*(5*(B+4)))
  omega

theorem mustMove {r : Nat → Int} (lower : ∀t,2*↑(t/5:Nat)<r t)
    (up : ∀t,r t≤r (t+1)) (s : Nat) :
    ∃t,s≤t ∧ r t=r s ∧ r t<r (t+1) := by
  apply Classical.byContradiction
  intro no
  have g (n : Nat) : r (s+n)=r s := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have f := up (s+n)
      have e : r (s+n+1)≤r (s+n) :=
        Int.le_of_not_gt (fun u => no ⟨s+n,by omega,ih,u⟩)
      rw [←Nat.add_assoc]
      omega
  have a := g (5*(r s).toNat)
  have b := lower (s+5*(r s).toNat)
  omega

theorem between {r : Nat → Int} (up : ∀t,r t≤r (t+1)) {s t : Nat} (h : r s=r t)
    (k : Nat) (a : s≤k) (b : k≤t) : r k=r s := by
  have m (i j : Nat) (l : i≤j) : r i≤r j := by
    induction l with
    | refl => exact Int.le_refl _
    | step j ih => exact Int.le_trans ih (up _)
  have u := m k t b
  have v := m s k a
  omega

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Wake
