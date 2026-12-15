import Rule30.ForwardTandemRead

/-! The octal digits put every earlier power-of-two multiple a
definite distance below a Queue opening. This applies to arbitrary
earlier ages, including the whole duration of an append. -/
namespace Rule30.One
open Rotor.Front.Pair.Compass
open Queue (body)
open Pulse (Word)
open ForwardTandem (opening)

theorem value (n : Nat) (u : Word) : opening n u=8^n*(body u+2) := by
  rw [opening,Queue.formula,Nat.mul_succ (8^n) (body u+1),Nat.pow_mul]

theorem octal (u : Word) : 8^u.length≤2*body u+1 := by
  induction u with
  | nil => decide
  | cons b u ih =>
    rw [List.length_cons,Nat.pow_succ,body]
    omega

theorem ceiling (u : Word) (l : 0<u.length) : body u+2≤8^u.length := by
  have a := Queue.bounded u
  rw [Nat.pow_mul,show 2^3=8 from rfl] at a
  have b := Queue.twice u
  obtain ⟨k,e⟩ := Nat.exists_eq_add_of_le l
  rw [e,Nat.pow_add] at a ⊢
  simp only [Nat.pow_one] at a ⊢
  omega

theorem bounds (n : Nat) (w : Word) :
    8^(n+w.length)<2*opening n w ∧ opening n w≤2*8^(n+w.length) := by
  have h := Queue.bounded w
  rw [Nat.pow_mul,show 2^3=8 from rfl] at h
  have e := octal w
  rw [value,Nat.pow_add,Nat.mul_left_comm 2,Nat.mul_left_comm 2 (8^n) (8^w.length)]
  exact ⟨Nat.mul_lt_mul_of_pos_left (by omega) (Nat.pow_pos (by decide)),
    Nat.mul_le_mul_left _ (by omega)⟩

theorem added (n : Nat) (u v : Word) :
    opening n (u++v)=opening n u+8^(n+u.length)*body v := by
  rw [opening,Queue.added,Queue.limit,←Nat.mul_add,Nat.pow_mul,show 2^3=8 from rfl,
    Nat.add_comm (_*body v),Nat.add_right_comm]
  rfl

theorem lane (n : Nat) (u : Word) (l : 0<u.length) :
    8^(n+u.length)<2*opening n u ∧ opening n u≤8^(n+u.length) := by
  refine ⟨(bounds ..).1,?_⟩
  rw [value,Nat.pow_add]
  exact Nat.mul_le_mul_left _ (ceiling u l)

theorem earlier_block {a b c d : Nat} (p : d<2*a) (q : a≤d)
    (e : d*b<a+d*c) : d<2*((a+d*c)-d*b) := by
  have l : b≤c := by
    by_cases h : c+1≤b
    · have g := Nat.mul_le_mul_left d h
      rw [Nat.mul_succ] at g
      omega
    omega
  have := Nat.mul_le_mul_left d l
  omega

theorem multiple (n r t : Nat) (w : Word) (a : 0<t) (b : t<opening n w)
    (c : 8^r∣t) : 8^r<2*(opening n w-t) := by
  by_cases i : r≤n
  · have h : 8^r∣opening n w := by
      rw [value]
      exact Nat.dvd_trans (Nat.pow_dvd_pow _ i) (Nat.dvd_mul_right ..)
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt b) (Nat.dvd_sub h c)
    omega
  have j : r≤n+w.length := by
    by_cases z : n+w.length+1≤r
    · have u := Nat.pow_le_pow_right (by decide : 0<8) z
      rw [Nat.pow_succ] at u
      have v := Nat.le_of_dvd a c
      have e := (bounds n w).2
      omega
    omega
  let u := w.take (r-n)
  let v := w.drop (r-n)
  have e : n+u.length=r := by simp only [u,List.length_take];omega
  have f : u++v=w := List.take_append_drop ..
  obtain ⟨g,h⟩ := lane n u (by omega)
  rw [e] at g h
  obtain ⟨k,rfl⟩ := c
  rw [←f,added,e] at b ⊢
  exact earlier_block g h b

theorem dyadic (n k t : Nat) (w : Word) (a : 0<t) (b : t<opening n w)
    (c : 2^k∣t) : 2^k<8*(opening n w-t) := by
  have e : 8^(k/3)∣2^k := by
    rw [show 8=2^3 from rfl,←Nat.pow_mul]
    exact Nat.pow_dvd_pow _ (by omega)
  have f := multiple n (k/3) t w a b (Nat.dvd_trans e c)
  have h := Nat.pow_le_pow_right (by decide : 0<2) (show k≤3*(k/3)+2 by omega)
  rw [Nat.pow_add,Nat.pow_mul,show 2^3=8 from rfl,show 2^2=4 from rfl] at h
  omega

end Rule30.One
