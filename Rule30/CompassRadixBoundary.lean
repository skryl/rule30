import Rule30.CompassRadixRead

/-!
A write lands at or beyond the beginning of block i precisely
when the product of the first i radices divides the next count.
The test is also available from the physical address trace.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Radix

def start (w : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => w+1+start (w+1) i

def modulus (w : Nat) (p : Program) : Nat → Nat
  | 0 => 1
  | i+1 => (top w p+1)*modulus (w+1) p.tail i

theorem positive (w : Nat) (p : Program) (i : Nat) : 0<modulus w p i := by
  induction i generalizing w p with
  | zero => exact Nat.zero_lt_one
  | succ i ih => exact Nat.mul_pos (Nat.succ_pos _) (ih _ _)

theorem carried (w : Nat) (p : Program) (c : Nat) :
    (top w p+1) ∣ c+1 ↔ c%(top w p+1)=top w p := by
  let m := top w p
  have e : (m+1)*(c/(m+1))+c%(m+1)=c := Nat.div_add_mod _ _
  have z : c%(m+1)<m+1 := Nat.mod_lt c (Nat.succ_pos m)
  constructor
  · intro a
    have x : (c+1)%(m+1)=0 := Nat.mod_eq_zero_of_dvd a
    rw [show c+1=(m+1)*(c/(m+1))+(c%(m+1)+1) by omega,Nat.mul_add_mod] at x
    change c%(m+1)=m
    by_cases g : c%(m+1)<m
    · rw [Nat.mod_eq_of_lt (by omega)] at x;omega
    omega
  intro f
  exact ⟨c/(m+1)+1,by change c+1=(m+1)*(c/(m+1)+1);rw [Nat.mul_succ];change c%(m+1)=m at f;omega⟩

theorem boundary {w : Nat} (a : 0<w) (p : Program) (c i : Nat) :
    start w i≤pointer w p c ↔ modulus w p i ∣ c+1 := by
  induction i generalizing w p c with
  | zero => simp [start,modulus]
  | succ i ih =>
    rw [start,pointer,modulus]
    let m := top w p
    have z : c%(m+1)<m+1 := Nat.mod_lt c (Nat.succ_pos m)
    have u : m≤w := fits a p
    by_cases g : c%(m+1)<m
    · rw [if_pos g]
      apply iff_of_false
      · change c%(top w p+1)<top w p at g
        split <;> omega
      intro e
      have x : c%(m+1)=m := (carried w p c).mp (Nat.dvd_trans (Nat.dvd_mul_right _ _) e)
      omega
    rw [if_neg g,Nat.add_le_add_iff_left,ih (Nat.succ_pos _)]
    have e : c+1=(m+1)*(c/(m+1)+1) := by
      have t := Nat.div_add_mod c (m+1)
      rw [Nat.mul_succ];omega
    rw [e]
    exact ⟨Nat.mul_dvd_mul_left _,Nat.dvd_of_mul_dvd_mul_left (Nat.succ_pos m)⟩

theorem feedback (q : Panel) {w : Nat} (a : 0<w) (p : Program) (c i t : Nat) :
    let n := rank w p c
    let v := rank w p (c+1)
    q.crosses w (q.row n) t (start w i)=
      if t=q.span n v then some (decide (modulus w p i ∣ c+1)) else none := by
  obtain ⟨g,e⟩ := counter a p c
  dsimp only
  rw [e,q.passed g,decide_eq_decide.mpr (boundary a p c i)]

end Rule30.Rotor.Front.Pair.Compass.Radix
