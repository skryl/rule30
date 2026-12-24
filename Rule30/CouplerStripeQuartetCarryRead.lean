import Rule30.CouplerStripeQuartetCarryJoin
import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankShieldSync

/-! The value at one moving target distinguishes an arbitrary
loaded word and the incoming comparison. Each pair of different
loads forces actual writes to split and merge on every later cycle. -/
namespace Rule30.WriteChain.Quartet
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray)
open Strip.Head.Train.Compare.Order.Bridge.Bank
  (installed tap span seed ready phase enough lower defect taller clock)
open Strip.Head.Train.Compare.Order.Bridge.Bank.Shield (align)

variable {x y : Row} {s t n : Nat} {w v : Nat → Bool} {q b : Bool}

def Same (n : Nat) (w v : Nat → Bool) (q b : Bool) :=
  q=b ∧ ∀i : Nat,i<n → w i=v i

theorem shifted (h : installed x s n w q) (g : installed y t n v b)
    (d : Nat) (p : align s n w q+d=align t n v b) (a : 2*span n ∣ d) :
    Same n w v q b := by
  obtain ⟨m,rfl⟩ := a
  have z : ready seed n≤align s n w q := by
    have l := enough s n w
    unfold align
    split <;> omega
  have e := ((clock defect n).cycle.later z).times m
  have eq (i : Nat) (l : i≤tap n) : ray x s i=ray y t i := by
    have a := (Strip.Head.Train.Compare.Order.Bridge.Bank.Shield.start h) i (by omega)
    have c := (Strip.Head.Train.Compare.Order.Bridge.Bank.Shield.start g) i (by omega)
    simp only [Nat.add_zero] at a c
    rw [a,c,←p,Nat.two_mul]
    exact (e i (by unfold tap at l;omega)).symm
  refine ⟨h.2.1.symm.trans ((eq _ (by omega)).trans g.2.1),?_⟩
  intro i l
  have z : tap i<tap n := taller defect l
  exact (lower h i l).symm.trans ((eq _ (by omega)).trans (lower g i l))

theorem ahead (h : installed x s n w q) (g : installed y t n v b)
    (p : align s n w q≤align t n v b) (e : ¬Same n w v q b) :
    Responds (reg x (tap n) s) (reg y (tap n) t) (setupTime (span n)) (2*span n) := by
  let d := align t n v b-align s n w q
  have eq : align s n w q+d=align t n v b := Nat.add_sub_of_le p
  have r : span n=2^(n+2) := by rw [scale,Nat.pow_succ 2 (n+1),Nat.mul_comm]
  have f := installedEngine h
  apply f.source.mixed (installedEngine g).source f.residue (n+2) r d
    (fun u => e (shifted h g d eq u))
  intro i
  have a := (Strip.Head.Train.Compare.Order.Bridge.Bank.Shield.start h).after (d+i)
    (by omega) (tap n) (by omega)
  have c := (Strip.Head.Train.Compare.Order.Bridge.Bank.Shield.start g).after i
    (by omega) (tap n) (by omega)
  rw [←Nat.add_assoc,←Nat.add_assoc,eq] at a
  exact a.trans c.symm

theorem separateInputs (h : installed x s n w q) (g : installed y t n v b)
    (e : ¬Same n w v q b) :
    Responds (reg x (tap n) s) (reg y (tap n) t) (setupTime (span n)) (2*span n) := by
  rcases Nat.le_total (align s n w q) (align t n v b) with r|r
  · exact ahead h g r e
  exact (ahead g h r (fun u => e ⟨u.1.symm,fun i d => (u.2 i d).symm⟩)).reverse

end Rule30.WriteChain.Quartet
