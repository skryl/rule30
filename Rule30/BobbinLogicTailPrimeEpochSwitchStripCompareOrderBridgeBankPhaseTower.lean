import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankPhaseTrail
import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankPhaseFlight

/-! One common unbounded schedule, starting with a one-pin encoding.
Every rank gets a literal copy of that pin. All initial segments
repeat on the same two orbits with a common finite stride. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Phase
open Trio (bit)

def finish : Nat → Nat
  | 0 => 0
  | n+1 => copyAt (n+1) (finish n)+1

def sign (n : Nat) := control (n+1) (finish n)

theorem later (n : Nat) : finish n+position (n+1)<finish (n+1) := by
  have b := (selected (show 0<n+1 by omega) (finish n) (sign n)).1
  rw [start] at b
  rw [finish,copyAt]
  unfold sign at b
  omega

theorem grows (n : Nat) : n≤finish n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have z := later n
    exact Nat.lt_of_le_of_lt (Nat.le_trans ih (Nat.le_add_right _ _)) z

def Write (n u : Nat) :=
  Hit (position (n+1)) u (sign n) (sign n) ∧
    (∀q : Bool,bit (input q) (position (n+1)) (u+1)=q) ∧
    Trail (input false) (input true) 30 u (↑(position (n+1))-2) ∧
    Trail (input false) (input true) 30 (u+1) (position (n+1))

theorem tower (n k : Nat) :
    Write n (copyAt (n+1) (finish n)+2*span (n+1)*k) := by
  have z : 0<n+1 := by omega
  have g := permanent z (finish n) (sign n) k
  exact ⟨g,fun q => (copied z (finish n) k q).2.2,path g⟩

theorem every (m k n : Nat) (l : n≤m) :
    Write n (copyAt (n+1) (finish n)+2*span (m+1)*k) := by
  have f : span (n+1)∣span (m+1) :=
    Nat.mul_dvd_mul_left 4 (Nat.pow_dvd_pow 2 (Nat.succ_le_succ l))
  obtain ⟨d,g⟩ := f
  rw [g,←Nat.mul_assoc,Nat.mul_assoc (2*span (n+1))]
  exact tower n (d*k)

theorem returned (q : Bool) (n : Nat) :
    bit (input q) (position n) (finish n)=q := by
  cases n with
  | zero => rw [first,finish,bit];simpa [Carrier.ray,Rule30.run] using pin q
  | succ n =>
    have h := (tower n 0).2.1 q
    simpa only [Nat.mul_zero,Nat.add_zero,finish] using h

theorem direct {n d : Nat} (g : position (n+1)=30+2*d+2) (q : Bool) :
    let u := copyAt (n+1) (finish n)-d
    let b := gain (n+1) (finish n) d
    finish n≤u ∧ u+d+1=finish (n+1) ∧
      Rail.Contact (input q) 30 (position (n+1)) u d (q ^^ b) (sign n) (b ^^ sign n) := by
  obtain ⟨a,f,v⟩ := flight (by omega) g (finish n) (sign n) q 0
  simp only [date,Nat.mul_zero,Nat.add_zero] at a f v
  exact ⟨a,congrArg Nat.succ f,v⟩

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Phase
