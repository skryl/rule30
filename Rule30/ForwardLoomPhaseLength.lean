import Rule30.ForwardLoomPhaseDigits

/-! Decode the marker from equal residues, even when the lower
digits differ from those of the older common-phase tapes. -/
namespace Rule30.SparseTag.Tuned
open ForwardLoom.History (tag format cancel)

def label (N m : Nat) (b : Bool) := tag N (bias N) m+2*(bump m+lead b)

variable {N M m n : Nat} {b c : Bool}

private theorem lowerTag (a : N≤M) (i : Nat) : 2^N∣tag M (bias M) i/2 :=
  (Nat.dvd_add_iff_left (Nat.pow_dvd_pow 2 a)).mpr
    (Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega : N≤M+1)) (format M _ i))

private theorem parts (N m : Nat) (b : Bool) :
    label N m b/2=tag N (bias N) m/2+(bump m+lead b) := by
  unfold label
  omega

private theorem cut {x y : Nat} (h : x%2^(N+1)=y%2^(N+1)) : x/2%2^N=y/2%2^N := by
  rw [←Nat.mod_mul_left_div_self,←Nat.pow_succ,h,Nat.pow_succ,Nat.mod_mul_left_div_self]

theorem low (a : N≤M) (h : label N m b%2^(N+1)=label M n c%2^(N+1)) :
    (bump m+lead b)%2^N=(bump n+lead c)%2^N := by
  have e := cut h
  rw [parts,parts,←Nat.mod_add_mod,←Nat.mod_add_mod (tag M (bias M) n/2),
    Nat.mod_eq_zero_of_dvd (lowerTag (Nat.le_refl N) m),
    Nat.mod_eq_zero_of_dvd (lowerTag a n),Nat.zero_add,Nat.zero_add] at e
  exact e

theorem branch (a : 32≤N) (u : N≤M) (l : N+1≤k)
    (h : label N m b%2^k=label M n c%2^k) : b=c := by
  apply leadRank a (m:=m) (n:=n)
  apply low u
  rw [←Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 l),h,Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 l)]

theorem longer (a : 32≤N) (p : N%14=0) (g : N<M)
    (h : label N m b%2^(N+2)=label M n c%2^(N+2)) : False := by
  have f := branch a (Nat.le_of_lt g) (by omega : N+1≤N+2) h
  subst c
  have h₁ : label N m b%2^(N+1)=label M n b%2^(N+1) := by
    have k := Nat.pow_dvd_pow 2 (show N+1≤N+2 by omega)
    rw [←Nat.mod_mod_of_dvd _ k,h,Nat.mod_mod_of_dvd _ k]
  have y := low (Nat.le_of_lt g) h₁
  rw [Nat.add_comm,Nat.add_comm (bump n)] at y
  have z := bumpLift p (cancel (Nat.two_pow_pos _) y)
  have e := cut h
  rw [parts,parts,Nat.add_comm,Nat.add_comm (tag M (bias M) n/2),
    ←Nat.mod_add_mod,←Nat.mod_add_mod (bump n+lead b),
    ←Nat.mod_add_mod (bump m),z,Nat.mod_add_mod (bump n)] at e
  have r := cancel (Nat.two_pow_pos _) e
  rw [Nat.mod_eq_zero_of_dvd (lowerTag (by omega : N+1≤M) n)] at r
  have d := Nat.dvd_of_mod_eq_zero r
  have l := Nat.le_of_dvd (Nat.two_pow_pos N)
    ((Nat.dvd_add_iff_right d).mpr (format N (bias N) m))
  rw [Nat.pow_succ] at l
  have := Nat.two_pow_pos N
  omega

end Rule30.SparseTag.Tuned
