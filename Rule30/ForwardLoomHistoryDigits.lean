import Rule30.ForwardLoomStrideHistory

/-! Independent arm offsets. Their low digits identify the
chronological length, then the eastern operand. -/
namespace Rule30.ForwardLoom.History

def adjust (z : Nat) : Nat → Nat
  | 0 => 0
  | k+1 =>
    let a := adjust z k
    if (z+143*a)/2^k%2=0 then a else a+2^k

theorem divisible (z k : Nat) : 2^k ∣ z+143*adjust z k := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨u,h⟩ := ih
    rw [adjust,Nat.pow_succ]
    rw [h,Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)]
    split
    · refine ⟨u/2,?_⟩
      rw [h,Nat.mul_assoc,show 2*(u/2)=u by omega]
    · refine ⟨(u+143)/2,?_⟩
      rw [Nat.mul_add 143,←Nat.add_assoc,h,Nat.mul_assoc,
        show 2*((u+143)/2)=u+143 by omega,Nat.mul_add]
      rw [Nat.mul_comm 143]

def pad (N z : Nat) := adjust (z/2+2^N) (N+1)
def index (N z m : Nat) := pad N z+2^(N+1)*m
def tag (N z m : Nat) := z+286*index N z m

theorem format (N z m : Nat) : 2^(N+1) ∣ tag N z m/2+2^N := by
  have a := divisible (z/2+2^N) (N+1)
  rw [show tag N z m/2+2^N=z/2+2^N+143*pad N z+143*(2^(N+1)*m) by
    dsimp [tag,index];omega]
  exact Nat.dvd_add a
    (Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_right ..) _)

theorem longer {N M z v m n : Nat} (l : N<M) :
    tag N z m%2^(N+2)≠tag M v n%2^(N+2) := by
  intro e
  have d : 2^(N+1) ∣ tag M v n/2 :=
    (Nat.dvd_add_iff_left (Nat.pow_dvd_pow 2 (show N+1≤M by omega))).mpr
      (Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega : N+1≤M+1)) (format M v n))
  have b : 2^(N+1) ∣ tag N z m/2 := by
    apply Nat.dvd_of_mod_eq_zero
    rw [←Nat.mod_mul_left_div_self,←Nat.pow_succ,e,Nat.pow_succ,
        Nat.mod_mul_left_div_self,Nat.mod_eq_zero_of_dvd d]
  have c := Nat.le_of_dvd (Nat.two_pow_pos N) ((Nat.dvd_add_iff_right b).mpr (format N z m))
  rw [Nat.pow_succ] at c
  have := Nat.two_pow_pos N
  omega

theorem cancel {a m n k : Nat} (l : 0<k) (e : (a+m)%k=(a+n)%k) : m%k=n%k := by
  have h (z : Nat) : ((a+z)%k+(k-a%k))%k=z%k := by
    rw [Nat.mod_add_mod,Nat.add_comm a,Nat.add_assoc,Nat.add_mod,
      ←Nat.mod_add_mod a k (k-a%k),Nat.add_sub_of_le (Nat.le_of_lt (Nat.mod_lt _ l))]
    simp
  rw [←h m,←h n,e]

theorem count {N z m n : Nat} (a : 0<N) (u : m≤N) (v : n≤N)
    (e : tag N z m%2^(3*(N+3))=tag N z n%2^(3*(N+3))) : m=n := by
  have b (i : Nat) (g : i≤N) : 286*(2^(N+1)*i)<2^(3*(N+3)) := by
    have r := Nat.lt_of_le_of_lt g (Nat.lt_two_pow_self (n:=N))
    apply Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left
      (Nat.mul_lt_mul_of_pos_left r (Nat.two_pow_pos (N+1))) (by decide : 0<286))
    apply Nat.le_trans (Nat.mul_le_mul_right _ (by decide : 286≤2^9))
    rw [←Nat.pow_add,←Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  unfold tag index at e
  rw [Nat.mul_add 286,Nat.mul_add 286,←Nat.add_assoc,←Nat.add_assoc] at e
  have q := cancel (Nat.two_pow_pos _) e
  rw [Nat.mod_eq_of_lt (b m u),Nat.mod_eq_of_lt (b n v)] at q
  exact Nat.mul_left_cancel (Nat.two_pow_pos _) (Nat.mul_left_cancel (by decide : 0<286) q)

end Rule30.ForwardLoom.History
