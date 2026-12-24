import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankShieldRepeat

/-! Recover the reference phase from the literal lower taps, at
any time past the settling threshold. The observed tap pattern and
the phase of the fixed western carrier suffice. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Relay
open Carrier (Agree ray)
open Shield (align delay gate period)

def record (x : Row) (s i : Nat) := ray x s (tap i)

theorem congruent (s k : Nat) (w : Nat → Bool) : phase s k w%4=s%4 := by
  unfold phase base
  omega

theorem register (t n : Nat) (w : Nat → Bool) (q : Bool) :
    align t n w q%4=t%4 := by
  rw [align]
  have a := congruent t n w
  split
  · exact a
  unfold span
  omega

theorem count {a b k : Nat} (l : a≤b) (c : a%4=b%4) (h : ready seed k≤a)
    (e : ∀i : Nat,i<k → record seed a i=record seed b i) :
    ∃m : Nat,b=a+span k*m := by
  induction k with
  | zero =>
    refine ⟨b/4-a/4,?_⟩
    rw [show span 0=4 by rfl]
    omega
  | succ k ih =>
    have f := Nat.le_trans (settled defect (Nat.le_succ k)) h
    obtain ⟨q,g⟩ := ih f (fun i b => e _ (by omega))
    obtain ⟨m,d⟩ : ∃m : Nat,q=m+m ∨ q=m+m+1 := ⟨q/2,by omega⟩
    rcases d with d|d
    · exact ⟨m,by rw [g,d,double,Nat.mul_add,Nat.add_mul]⟩
    have u := e k (by omega)
    rw [record,record,g,d,Nat.mul_add,Nat.mul_one,Nat.mul_add,←Nat.add_mul,←Nat.add_assoc,
      show a+(span k+span k)*m+span k=a+span k+(span k+span k)*m by omega] at u
    have z := (((clock defect k).cycle.later
      (Nat.le_trans f (Nat.le_add_right a (span k)))).times m) _ (Int.le_refl _)
    change ray seed (a+span k+(span k+span k)*m) (tap k)=ray seed (a+span k) (tap k) at z
    rw [z] at u
    exact False.elim ((show ∀r : Bool,r≠(!r) by decide) _ (u.trans ((clock defect k).flip _ f)))

theorem same {a b k : Nat} (c : a%4=b%4) (ha : ready seed k≤a)
    (hb : ready seed k≤b) (e : ∀i : Nat,i<k → record seed a i=record seed b i) :
    Agree (↑(tap k)-1) (ray seed a) (ray seed b) := by
  rcases Nat.le_total a b with l|l
  · obtain ⟨m,g⟩ := count l c ha e
    rw [g]
    exact fun i v => ((((clock defect k).prior.later ha).times m) _ v).symm
  obtain ⟨m,g⟩ := count l c.symm hb (fun i v => (e i v).symm)
  rw [g]
  exact ((clock defect k).prior.later hb).times m

theorem canonical {x : Row} {t k a : Nat} (c : a%4=t%4) (ha : ready seed k≤a)
    (h : Agree (↑(tap k)-1) (ray x t) (ray seed a)) :
    Agree (↑(tap k)-1) (ray x t) (ray seed (phase t k (record x t))) := by
  have z : ∀i : Nat,i<k → record seed a i=record seed (phase t k (record x t)) i := by
    intro i l
    have g : tap i<tap k := taller defect l
    exact (h _ (by omega)).symm.trans (loaded t k (record x t) i l).symm
  exact fun i l => (h _ l).trans ((same (c.trans (congruent _ _ _).symm) ha (enough _ _ _) z) _ l)

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Relay
