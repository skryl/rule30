import Rule30.CouplerStripeBankQueryRestore
import Rule30.CouplerStripeQuartetEngine
import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankShieldLiterals

/-! Loading port for a register of any width. Compare with the reference trajectory at the same date. Earlier taps and the data bits presented at the port are independent. -/
namespace Rule30.WriteChain.Bank.Query
open Carrier (ray Agree)
open Strip.Head.Train.Compare.Order.Bridge.Bank
open Strip.Head.Train.Compare.Order.Bridge.Bank.Relay (record)
set_option Elab.async false
set_option maxRecDepth 4200
set_option maxHeartbeats 1000000

variable {x y : Row} {n t : Nat} {w : Nat → Bool} {a h b q : Bool}

def value (t n : Nat) (w : Nat → Bool) (a h b : Bool) :=
  answer (Degree.delta t n 0 1 w) a h b

structure At (x : Row) (t n : Nat) (w : Nat → Bool) (a h b : Bool) : Prop where
  past : Agree (↑(tap n)-3) (ray x t) (ray seed (phase t n w))
  ask : ray x t (↑(tap n)-2)=a
  gate : ray x t (↑(tap n)-1)=h
  data : ray x t (tap n)=b

theorem room (n : Nat) : 30≤tap n := by
  cases n with
  | zero => rw [Shield.firstRank];omega
  | succ k =>
    have z : tap 0<tap (k+1) := taller defect (by omega)
    rw [Shield.firstRank] at z
    omega

theorem gap {i n : Nat} (l : i<n) : tap i+10≤tap n := by
  have r (j : Nat) : span j=2*2^(j+1) := by rw [span,Nat.pow_succ];omega
  have f := (Quartet.ofTap (clock defect i) _ (r i)).separate
    (Quartet.ofTap (clock defect n) _ (r n))
    (by have z := taller defect l;omega)
  unfold tap
  omega

theorem At.lower (c : At x t n w a h b) (i : Nat) (l : i<n) :
    ray x t (tap i)=w i := by
  have g := gap l
  rw [c.past _ (by omega),loaded t n w i l]

theorem bind (c : At x t n w a h b) (z : installed y t n w (value t n w a h b)) :
    Pair (ray x t) (ray y t) (tap n) := by
  constructor
  · intro i l
    exact (c.past i l).trans (z.1 _ (by omega)).symm
  · intro u
    rw [←Carrier.add]
    exact below z u
  rw [c.ask,c.gate,c.data,z.2.1,value,(Degree.write z (Nat.le_refl _)).2.1]

theorem complement (z : installed y t n w q) (u : Nat) :
    ray (ray y t) (u+span n) (tap n)=(!ray (ray y t) u (tap n)) := by
  rw [←Carrier.add,←Carrier.add]
  exact flips z u

theorem minSpan (n : Nat) : 4≤span n := by
  have s := Nat.two_pow_pos n
  unfold span
  omega

theorem steady (c : At x t n w a h b) (z : installed y t n w (value t n w a h b))
    {u : Nat} (l : span n<u) :
    Agree (tap n) (ray x (t+u)) (ray y (t+u)) := by
  rw [Carrier.add,Carrier.add]
  exact samePrefix (bind c z) (by rw [Nat.add_comm (span n)];exact complement z 1) l

end Rule30.WriteChain.Bank.Query
