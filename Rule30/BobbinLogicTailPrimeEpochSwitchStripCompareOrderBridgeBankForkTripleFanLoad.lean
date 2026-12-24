import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTripleFanSeries

/-! Prepare either prior target value at the selected rank. A
single additional phase bit changes that target without changing
any lower operation after the relevant transient. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Triple.Fan
open Carrier (ray sample Agree)
open Rail (Contact)

def initialBit (n : Nat) (r s : Bool) :=
  sample (layout r s) (arrive n) (site n)

def load (n : Nat) (r s c : Bool) :=
  if initialBit n r s=c then layout r s else ray (layout r s) (width n)

theorem blank (r s : Bool) (t : Nat) (j : Int) (l : 37+2*↑t<j) :
    ray (layout r s) t j=false := by
  induction t generalizing j with
  | zero =>
    simpa [ray,Rule30.run] using finite r s j (Or.inr (by omega))
  | succ t ih =>
    rw [Carrier.advance,ih _ (by omega),ih _ (by omega),ih _ (by omega)]
    rfl

theorem finiteLoad (n : Nat) (r s c : Bool) (j : Int) (l : j<0 ∨ 37+2*↑(width n)<j) :
    load n r s c j=false := by
  rw [load]
  split
  · exact finite _ _ _ (by omega)
  rcases l with l|l
  · exact ((root r s).after _).blank _ l
  exact blank _ _ _ _ l

theorem prefixAt (n : Nat) (r s c : Bool) (t : Nat) (l : ready n≤t) :
    Agree (↑(site n)-1) (ray (load n r s c) t) (ray (layout r s) t) := by
  rw [load]
  split
  · exact fun _ _ => rfl
  rw [←Carrier.add,Nat.add_comm]
  exact ((Phase.Arc.shiftedPair (pair n) r s).right t l).lower

theorem prepared (n : Nat) (r s c : Bool) : Trio.bit (load n r s c) (site n) (arrive n)=c := by
  have e : initialBit n r s=Trio.bit (layout r s) (site n) (arrive n) :=
    Carrier.sample_eq _ _ _
  rw [load,e]
  split
  · assumption
  rename_i z
  obtain ⟨_,_,_,_,_,_,y⟩ := series n
  have f := (y r s 0).again
  rw [Nat.mul_zero,Nat.add_zero,←arrive] at f
  rw [Trio.bit,←Carrier.add,Nat.add_comm]
  exact f.trans ((show ∀a b : Bool,a≠b → (!a)=b by decide) _ _ z)

theorem independent (n : Nat) (r s : Bool) (t : Nat) (l : ready n≤t) :
    Address (load n r s false) (load n r s true) t (site n) := by
  have y := (Phase.Arc.shiftedPair (pair n) r s).right t l
  refine ⟨fun j h => (prefixAt n r s false t l j h).trans
    (prefixAt n r s true t l j h).symm,?_⟩
  cases h : initialBit n r s <;> simp only [load,h,if_true,if_false,Bool.false_eq_true,
    Bool.true_eq_false,←Carrier.add,Nat.add_comm (width n),layout,y.flip]
  · exact (show ∀a : Bool,a≠(!a) by decide) _
  exact (show ∀a : Bool,(!a)≠a by decide) _

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Triple.Fan
