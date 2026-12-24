import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankPhaseArc

/-! If the two differences never coincided, a corrected target bit
would repeat after each 2p ticks. Its correction repeats at the
target half-period, while the actual target complements. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Phase.Arc
open Carrier (ray)
open Rail (Pair)
open Trio (bit)

def potential (x : Row) (i j p d u : Nat) :=
  bit x j (u+d) ^^ total x i j p d u p

variable {x : Row} {i j p d u s h : Nat}

theorem preserved (a : Pair x s i j (p+p) h) (l : s≤u)
    (e : ∀v : Nat,u≤v → v<u+(p+p) → ¬signal x i j p d v) :
    potential x i j p d (u+(p+p))=potential x i j p d u := by
  have z := sum a l e p (Nat.le_refl _)
  rw [gap,gap] at z
  rw [potential,potential,show u+(p+p)+d=u+d+p+p by omega]
  exact (show ∀a b c f g : Bool,(b ^^ c)=(a ^^ b ^^ (f ^^ g)) →
    (c ^^ g)=(a ^^ f) by decide) _ _ _ _ _ z

theorem multiple (a : Pair x s i j (p+p) h) (l : s≤u)
    (k : Nat) (e : ∀v : Nat,u≤v → v<u+(p+p)*k → ¬signal x i j p d v) :
    potential x i j p d (u+(p+p)*k)=potential x i j p d u := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ,←Nat.add_assoc] at e ⊢
    exact (preserved a (by omega) (fun v g b => e _ (by omega) b)).trans
      (ih (fun v g b => e _ g (by omega)))

theorem laterTotal (a : Pair x s i j (p+p) h) (l : s≤u) (d k : Nat) :
    total x i j p d (u+h) k=total x i j p d u k := by
  induction k with
  | zero => rw [total,total]
  | succ k ih =>
    have z := a.order
    rw [total,total,ih,lane,lane,gap,gap,bit,bit,source,source,
      show u+h+k=u+k+h by omega,show u+k+h+p=u+k+p+h by omega,
      show u+k+h+d=u+k+d+h by omega,
      (a.right (u+k) (by omega)).lower _ (by omega),
      (a.right (u+k+p) (by omega)).lower _ (by omega),
      (a.right (u+k+d) (by omega)).lower _ (by omega)]
    rfl

theorem existsSignal (a : Pair x s i j (p+p) h) (l : s≤u) (d : Nat) :
    ∃v : Nat,u≤v ∧ v<u+h ∧ signal x i j p d v := by
  apply Classical.byContradiction
  intro bad
  have b : (p+p)∣h := Nat.dvd_trans ⟨2,(Nat.mul_two _).symm⟩ a.ratio
  obtain ⟨k,z⟩ := b
  have f := multiple (d:=d) a l k (fun v r e g => bad ⟨v,r,by rw [z];exact e,g⟩)
  rw [←z,potential,potential,laterTotal a l,bit,bit,show u+h+d=u+d+h by omega,
    (a.right (u+d) (by omega)).flip] at f
  exact (show ∀b r : Bool,((!b) ^^ r)≠(b ^^ r) by decide) _ _ f

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Phase.Arc
