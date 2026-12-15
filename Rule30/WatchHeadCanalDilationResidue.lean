import Rule30.WatchHeadCanalDilationRank

/-! Five copies clear every control and padding contribution modulo
eleven. No local phase adjustment is needed after the common build. -/
namespace Rule30.SparseTag.Square.Dilation
open Rotor.Front.Pair.Compass.Queue (launch formula)
open Rotor.Front.Pair.Compass.Queue renaming body → digit, append → concatenate
open Octet (hole)
set_option maxRecDepth 4500

def series (a : Nat) := 1+a*(1+a*(1+a*(1+a)))

theorem five (w : Bits) : digit (copies w 5)=series (2^(3*w.length))*digit w := by
  simp only [copies,concatenate,show digit []=0 from rfl,Nat.mul_zero,Nat.add_zero,
    series,Nat.add_mul,Nat.one_mul,Nat.mul_assoc]

theorem clear (p : Bool) : 11∣digit (block p) := by
  rw [block,five]
  apply Nat.dvd_mul_right_of_dvd
  cases p
  · rw [show (tile false).length=42 from rfl]
    decide +kernel
  rw [show (tile true).length=56 from rfl]
  decide +kernel

theorem blank : 11∣digit (copies (hole false) 5) := by
  rw [five,show (hole false).length=14 from rfl]
  apply Nat.dvd_mul_right_of_dvd
  decide +kernel

theorem together {x y : Bits} (a : 11∣digit x) (b : 11∣digit y) : 11∣digit (x++y) := by
  rw [concatenate]
  exact Nat.dvd_add a (Nat.dvd_mul_left_of_dvd b _)

theorem low (xs : Bits) : 11∣digit (lead xs) ∧ 11∣digit (spare xs) := by
  induction xs with
  | nil => exact ⟨Nat.dvd_zero _,Nat.dvd_zero _⟩
  | cons p xs ih =>
    refine ⟨together (clear p) ih.1,?_⟩
    cases p
    · exact together blank ih.2
    exact ih.2

theorem high (b : Nat) : 11∣digit (fixed b) := by
  induction b with
  | zero => exact Nat.dvd_zero _
  | succ b ih =>
    rw [show fixed (b+1)=block true++fixed b by rw [fixed,fixed,base,base,Nat.mul_succ];rfl]
    exact together (clear true) ih

theorem preserved (xs : Bits) : factor xs%11=1 := by
  rw [factor,orderEq,Nat.pow_mul]
  induction lows xs with
  | zero => rfl
  | succ k ih => rw [Nat.pow_succ,Nat.mul_mod,ih,show 2^210%11=1 by decide]

theorem cycles (n : Nat) (xs : Bits) : 11∣delta n xs := by
  have a := congrArg (·%11) (affix n xs)
  dsimp only at a
  have h := Nat.mod_eq_zero_of_dvd (high xs.length)
  have j := Nat.mod_eq_zero_of_dvd (low xs).1
  have k := Nat.mod_eq_zero_of_dvd (low xs).2
  rw [lift,formula,formula,Nat.pow_zero,Nat.one_mul,Nat.one_mul,
    Nat.add_mod (_*_) (_*_ ) 11,Nat.mul_mod (factor xs),preserved,Nat.mul_mod (2^_),k] at a
  omega

end Rule30.SparseTag.Square.Dilation
