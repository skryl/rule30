import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankRank

/-! Choose an arbitrary assignment of lower physical taps without
using the value that the remote computation will produce. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank
open Carrier (Agree ray background)

def dial (x : Row) (s : Nat) (w : Nat → Bool) : Nat → Nat
  | 0 => 0
  | i+1 =>
    let k := dial x s w i
    if Carrier.sample x (s+4*k) (rank x i)=w i then k else k+2^i

theorem size (x : Row) (s : Nat) (w : Nat → Bool) (i : Nat) : dial x s w i<2^i := by
  induction i with
  | zero => simp [dial]
  | succ i ih =>
    rw [dial,Nat.pow_succ]
    split <;> omega

theorem dependsOn (x : Row) (s : Nat) (w v : Nat → Bool) (i : Nat)
    (h : ∀j : Nat,j<i → w j=v j) : dial x s w i=dial x s v i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [dial,dial,ih (fun j b => h _ (by omega)),h i (by omega)]

theorem set {x : Row} (h : splitAtOne x) (s : Nat) (w : Nat → Bool)
    (n : Nat) (l : ready x n≤s) (i : Nat) (a : i<n) :
    ray x (s+4*dial x s w n) (rank x i)=w i := by
  induction n with
  | zero => omega
  | succ n ih =>
    have f := Nat.le_trans (settled h (Nat.le_succ n)) l
    have r : (rank x n-1)*span n≤s+4*dial x s w n := Nat.le_trans f (Nat.le_add_right _ _)
    rw [dial]
    rw [Carrier.sample_eq]
    by_cases z : i=n
    · subst i
      split
      · assumption
      rename_i u
      rw [Nat.mul_add,←Nat.add_assoc,←span,(clock h n).flip _ r]
      exact (show ∀a b : Bool,a≠b → (!a)=b by decide) _ _ u
    have c := ih f (by omega)
    split
    · exact c
    rw [Nat.mul_add,←Nat.add_assoc,←span,
      (clock h n).prior.later r _ (by have b := taller h (show i<n by omega);omega)]
    exact c

def base (t n : Nat) := t+4*ready seed n

def phase (t n : Nat) (w : Nat → Bool) :=
  base t n+4*dial seed (base t n) w n

def tap (n : Nat) := rank seed n

theorem loaded (t n : Nat) (w : Nat → Bool) (i : Nat) (b : i<n) :
    ray seed (phase t n w) (tap i)=w i :=
  set defect _ w n (by unfold base;omega) i b

theorem enough (t n : Nat) (w : Nat → Bool) : ready seed n≤phase t n w := by
  unfold phase base
  omega

theorem aligned (t n : Nat) (w : Nat → Bool) :
    ray background (phase t n w)=ray background t := by
  have f (i k : Nat) : ray background (i+4*k)=ray background i := by
    rw [Nat.add_comm,Carrier.add,period]
  rw [phase,f,base,f]

theorem access (t n : Nat) (w : Nat → Bool) (u : Nat) :
    ray seed (phase t n w+u) (↑(tap n)-1)=false :=
  (clock defect n).guard (Nat.le_trans (enough t n w) (Nat.le_add_right _ _))

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank
