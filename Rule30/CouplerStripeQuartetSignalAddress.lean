import Rule30.CouplerStripeQuartetSignalWest

/-! A loaded tap flips after P ticks. Every address to its west
has period dividing P. This determines the position of the upper
tap, even if no position was provided to the decoder. -/
namespace Rule30.WriteChain.Quartet.Signal
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray)
open Strip.Head.Train.Compare.Order.Bridge.Bank
  (installed tap span lower taller defect flips unchanged)
open Strip.Head.Train.Compare.Order.Bridge.Bank.Shield (repeatLow period length)

variable {x y : Row} {s t d n : Nat} {k l : Int} {w v : Nat → Bool} {q b : Bool}

theorem Prefix.order (p : Prefix x y s t k l d)
    (h : installed x s n w q) (g : installed y t n v b) (a : ↑(tap n)≤k) :
    k≤l := by
  apply Int.le_of_not_gt
  intro c
  have e := p.west _ a
  have f := e (d+span n) (by omega)
  have z := flips h d
  unfold Strip.Head.Train.Compare.Order.Bridge.Bank.get at z
  rw [z,e d (by omega),←Nat.add_assoc t d,unchanged g d _ (by omega)] at f
  exact (show ∀x : Bool,(!x)≠x by decide) _ f

theorem Prefix.readAt (p : Prefix x y s t k k d)
    (h : installed x s n w q) (g : installed y t n v b) (a : ↑(tap n)≤k)
    (j : Int) (c : j≤↑(tap n)) : ray x s j=ray y t j := by
  have f : d≤period n*d := by
    have h := Nat.mul_le_mul_right d (length n)
    omega
  have e := p.west j (by omega) _ f
  rw [show k+(j-k)=j by omega,repeatLow h d j c,repeatLow g d j c] at e
  exact e

theorem Prefix.unique (p : Prefix x y s t k l d)
    (h : installed x s n w q) (g : installed y t n v b)
    (a : ↑(tap n)≤k) (c : ↑(tap n)≤l) :
    k=l ∧ Same n w v q b := by
  have z := Int.le_antisymm (p.order h g a) (p.symm.order g h c)
  subst l
  refine ⟨rfl,h.2.1.symm.trans ((p.readAt h g a _ (by omega)).trans g.2.1),?_⟩
  intro i u
  have e : tap i<tap n := taller defect u
  exact (lower h i u).symm.trans ((p.readAt h g a _ (by omega)).trans (lower g i u))

end Rule30.WriteChain.Quartet.Signal
