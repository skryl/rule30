import Rule30.ForwardLoomAgeUnique

/-! Powers and geometric sums for the two fixed frame widths. -/
namespace Rule30.ForwardLoom.Weights
open SparseTag (Bits)
open SparseTag.Duel (copies)
open Rotor.Front.Pair.Compass.Queue

def series (p c k : Nat) := (2^(p*k)-1)*c/(2^p-1)

private theorem delta (p k : Nat) :
    (2^(p*(k+1))-1)=(2^p-1)+2^p*(2^(p*k)-1) := by
  rw [Nat.mul_succ,Nat.pow_add,Nat.mul_comm (2^(p*k)),
    Nat.mul_sub,Nat.mul_one]
  have a : 0<2^p := Nat.two_pow_pos _
  have b : 2^p≤2^p*2^(p*k) := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  omega

theorem expands {p : Nat} (h : 0<p) (c k : Nat) :
    (2^p-1)*series p c k=(2^(p*k)-1)*c := by
  have a : 0<2^p-1 := by
    have : 2^1≤2^p := Nat.pow_le_pow_right (by decide) h
    omega
  apply Nat.mul_div_cancel' (by
    induction k with
    | zero => exact ⟨0,by simp⟩
    | succ k ih =>
      obtain ⟨r,g⟩ := ih
      refine ⟨c+2^p*r,?_⟩
      rw [delta,Nat.add_mul,Nat.mul_add,Nat.mul_assoc,g]
      ac_rfl)

theorem stepSeries {p : Nat} (h : 0<p) (c k : Nat) :
    series p c (k+1)=c+2^p*series p c k := by
  have a : 0<2^p-1 := by
    have : 2^1≤2^p := Nat.pow_le_pow_right (by decide) h
    omega
  apply Nat.eq_of_mul_eq_mul_left a
  rw [expands h,delta,Nat.add_mul,Nat.mul_add,Nat.mul_assoc,←expands h]
  ac_rfl

theorem sizeCopies (u : Bits) (k : Nat) : (copies u k).length=u.length*k := by
  induction k with
  | zero => simp [copies]
  | succ k ih => rw [copies,List.length_append,ih,Nat.mul_succ,Nat.add_comm]

theorem packed (u : Bits) (l : 0<u.length) (k : Nat) :
    body (copies u k)=series (3*u.length) (body u) k := by
  induction k with
  | zero => simp [copies,body,series]
  | succ k ih =>
    rw [copies,append,ih,stepSeries (by omega)]

end Rule30.ForwardLoom.Weights
