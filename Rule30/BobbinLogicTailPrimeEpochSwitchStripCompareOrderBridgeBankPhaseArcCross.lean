import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankPhaseArcParity

/-! Odd control parity can be imposed at an instant when the
sender varies with either phase bit. Otherwise its four-phase
signature would telescope and forbid the target complement. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Phase.Arc
open Rail (Pair)
open Trio (bit)

variable {x : Row} {i j p d u s h : Nat}

private theorem fold (a : Pair x s i j (p+p) h) (l : s≤u)
    (e : ∀v : Nat,u≤v → v<u+block p → ¬cross x i j p d v)
    (m : Nat) (b : m≤p) :
    signature x j p (u+d+m)=(signature x j p (u+d) ^^
      (total x i j p d u m ^^ total x i j p d (u+block p) m)) := by
  induction m with
  | zero => simp [total]
  | succ m ih =>
    have z := bridge a (show s≤u+m by omega)
      (e _ (by omega) (by unfold block;omega)) (e _ (by omega) (by unfold block;omega))
    rw [show u+m+d=u+d+m by omega,show u+m+block p=u+block p+m by omega] at z
    rw [←Nat.add_assoc,advances a (by omega),z,ih (by omega),total,total]
    simp only [Bool.xor_assoc,Bool.xor_comm,Bool.xor_left_comm]

theorem across (a : Pair x s i j (p+p) h) (l : s≤u)
    (e : ∀v : Nat,u≤v → v<u+block p → ¬cross x i j p d v) :
    potential x i j p d (u+block p)=potential x i j p d u := by
  have g := fold a l e p (Nat.le_refl _)
  rw [signature,signature,show u+d+p+p=u+d+(p+p) by omega,
    show u+d+p+(p+p)=u+d+(p+p)+p by omega,
    show u+d+(p+p)+p+p=u+block p+d by unfold block;omega] at g
  rw [potential,potential]
  exact (show ∀a b c d e v w : Bool,
      (b ^^ c ^^ (d ^^ e))=(a ^^ b ^^ (c ^^ d) ^^ (v ^^ w)) →
      (e ^^ w)=(a ^^ v) by decide) _ _ _ _ _ _ _ g

private theorem repeatBlocks (a : Pair x s i j (p+p) h) (l : s≤u)
    (k : Nat) (e : ∀v : Nat,u≤v → v<u+block p*k → ¬cross x i j p d v) :
    potential x i j p d (u+block p*k)=potential x i j p d u := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ,←Nat.add_assoc] at e ⊢
    exact (across a (by omega) (fun v g b => e _ (by omega) b)).trans
      (ih (fun v g b => e _ g (by omega)))

theorem existsCross (a : Pair x s i j (p+p) h) (l : s≤u) (d : Nat) :
    ∃v : Nat,u≤v ∧ v<u+h ∧ cross x i j p d v := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨k,z⟩ := (show block p∣h from a.ratio)
  have f := repeatBlocks (d:=d) a l k (fun v r e g => bad ⟨v,r,by rw [z];exact e,g⟩)
  rw [←z,potential,potential,laterTotal a l,bit,bit,show u+h+d=u+d+h by omega,
    (a.right (u+d) (by omega)).flip] at f
  exact (show ∀b r : Bool,((!b) ^^ r)≠(b ^^ r) by decide) _ _ f

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Phase.Arc
