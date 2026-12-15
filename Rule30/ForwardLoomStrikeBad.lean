import Rule30.ForwardLoomStrikeResidue

/-! Neither of the two possible residues at a mismatch can
begin a nonempty Queue tape. -/
namespace Rule30.SparseTag.Strike
open Rotor.Front.Pair.Compass.Queue (launch formula aligned)
open Rotor.Front.Pair.Compass.Queue renaming body → digit
open Rotor.Front.Pair.Compass.Queue.Fast (Clock precision)

def Bad (k x : Nat) := ∃ a : Nat,(a=1 ∨ a=63) ∧ x%2^(k+6)=2^k*a

theorem bad {x y k : Nat} (d : 2^(k+6)∣y) (h : Gap k x y ∨ Gap k y x) :
    Bad k x := by
  have g : 2^(k+6)=2^k*64 := Nat.pow_add 2 k 6
  have p := Nat.two_pow_pos k
  rcases h with h|h
  · refine ⟨1,.inl rfl,?_⟩
    rw [Gap,←Nat.mod_add_mod,Nat.mod_eq_zero_of_dvd d,Nat.zero_add] at h
    rw [h,Nat.mod_eq_of_lt (by omega),Nat.mul_one]
  refine ⟨63,.inr rfl,?_⟩
  rw [Gap,Nat.mod_eq_zero_of_dvd d] at h
  have e : x+2^k+2^k*63=x+2^(k+6) := by omega
  have f := congrArg (fun a => a%2^(k+6)) e
  dsimp only at f
  rw [←Nat.mod_add_mod (x+2^k),←h,Nat.zero_add,Nat.add_mod_right,
    Nat.mod_eq_of_lt (by omega)] at f
  exact f.symm

theorem Bad.bit {k x : Nat} (h : Bad k x) : x%2^(k+1)=2^k := by
  obtain ⟨a,u,v⟩ := h
  rw [←Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega : k+1≤k+6)),v,Nat.pow_succ,
    Nat.mul_mod_mul_left]
  rcases u with rfl|rfl <;> exact Nat.mul_one _

private theorem unique {k j x : Nat} (p : x%2^(k+1)=2^k) (q : x%2^(j+1)=2^j) : j=k := by
  have f (m n : Nat) (h : x%2^(m+1)=2^m) (g : x%2^(n+1)=2^n) : n≤m := by
    apply Nat.le_of_not_lt
    intro l
    rw [←Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega : m+1≤n+1)),g,
      Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 l)] at h
    exact Nat.ne_of_gt (Nat.two_pow_pos m) h.symm
  exact Nat.le_antisymm (f _ _ p q) (f _ _ q p)

theorem Bad.reject {k x : Nat} (h : Bad k x) (j : Nat) (b : Bool) (v : Bits) :
    x%2^(j+6)≠launch j (b::v)%2^(j+6) := by
  intro f
  have l : x%2^(j+1)=2^j := by
    have d := Nat.pow_dvd_pow 2 (by omega : j+1≤j+6)
    rw [←Nat.mod_mod_of_dvd _ d,f,Nat.mod_mod_of_dvd _ d,Rotor.Front.Pair.Compass.Queue.Fast.digit]
  have t := unique h.bit l
  subst j
  obtain ⟨a,u,r⟩ := h
  rw [r,formula,Nat.pow_add,Nat.mul_mod_mul_left] at f
  have z := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) f
  rw [digit,show 2^6=64 from rfl] at z
  cases v with
  | nil => rw [digit] at z;cases b <;> simp at z <;> omega
  | cons d v => rw [digit] at z;cases b <;> cases d <;> simp at z <;> omega

theorem Bad.excludes {c : Clock} {n k : Nat} (h : Bad k (c.E+n))
    (j : Nat) (b : Bool) (v : Bits) : c.parse (c.row n) j (b::v)=false := by
  apply Bool.eq_false_iff.mpr
  intro g
  rw [Clock.parse,c.test] at g
  have d := Nat.pow_dvd_pow 2 (by unfold precision;rw [List.length_cons];omega :
    j+6≤precision j (b::v))
  apply h.reject j b v
  rw [←Nat.mod_mod_of_dvd _ d,g,Nat.mod_mod_of_dvd _ d]

end Rule30.SparseTag.Strike
