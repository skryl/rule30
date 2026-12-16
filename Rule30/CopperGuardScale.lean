import Rule30.CopperGuardGate

/-!
On a stream segment (a,b], count the positive returns at each
dyadic scale. Whether any count equals 155 can be decided without
knowing which scale holds the last packet.
-/
namespace Rule30.Rotor.Front.Pair.Compass.CopperGuard

def count (a b r : Nat) := b/2^r-a/2^r

def Seen (a b : Nat) := ∃ r, count a b r=155

variable {a b k : Nat}

theorem narrow (r : Nat) (h : count a b r=155) :
    a+154*2^r<b ∧ b<a+156*2^r := by
  unfold count at h
  have monotone {x y : Nat} (e : x≤y) : x/2^r≤y/2^r :=
    (Nat.le_div_iff_mul_le (Nat.two_pow_pos r)).mpr (Nat.le_trans (Nat.div_mul_le_self ..) e)
  constructor
  · exact Nat.lt_of_not_le fun g => by
      have z := monotone g
      rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos _)] at z;omega
  exact Nat.lt_of_not_le fun g => by
    have z := monotone g
    rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos _)] at z;omega

theorem gap (d : Nat) (lo : 156*2^k≤2^d*(b-a))
    (hi : 2^d*(b-a)≤308*2^k) : ¬Seen a b := by
  rintro ⟨r,h⟩
  obtain ⟨l,u⟩ := narrow r h
  by_cases f : d+r≤k
  · have g := Nat.mul_lt_mul_of_pos_left (show b-a<156*2^r by omega) (Nat.two_pow_pos d)
    rw [Nat.mul_left_comm _ 156,←Nat.pow_add] at g
    have z := Nat.pow_le_pow_right (by decide : 0<2) f
    omega
  have g := Nat.mul_lt_mul_of_pos_left (show 154*2^r<b-a by omega) (Nat.two_pow_pos d)
  rw [Nat.mul_left_comm _ 154,←Nat.pow_add] at g
  have z := Nat.pow_le_pow_right (by decide : 0<2) (show k+1≤d+r by omega)
  rw [Nat.pow_succ] at z
  omega

theorem stable (x : a<2^k) (l : 156*2^k≤b) (u : b<310*2^k) :
    ¬Seen a b := by
  rintro ⟨r,h⟩
  by_cases q : r<k
  · have z := Nat.pow_le_pow_right (by decide : 0<2) (show r+1≤k by omega)
    rw [Nat.pow_succ] at z
    have := (narrow _ h).2
    omega
  by_cases e : r=k
  · subst r
    have g := (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr l
    rw [count,Nat.div_eq_of_lt x] at h
    omega
  have z := Nat.pow_le_pow_right (by decide : 0<2) (show k+1≤r by omega)
  rw [Nat.pow_succ] at z
  have g : b/2^r<155 := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr (by omega)
  rw [count,Nat.div_eq_of_lt (show a<2^r by omega)] at h;omega

theorem hit (x : a<2^k) (l : 155*2^k≤b) (u : b<156*2^k) :
    Seen a b := by
  have g := (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr l
  have f := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr u
  exact ⟨k,by rw [count,Nat.div_eq_of_lt x];omega⟩

end Rule30.Rotor.Front.Pair.Compass.CopperGuard
