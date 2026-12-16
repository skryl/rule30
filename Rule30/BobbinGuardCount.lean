import Rule30.BobbinGuardEcho

/-! The precision needed to exclude every earlier eastern replay
is exactly the live tape length plus one, except for all-high tapes
(including empty), where one more rank is needed. -/
namespace Rule30.ForwardLoom.Bobbin.Guard
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock)
open Queue.Binary (age body bounds)
set_option Elab.async false

def depth (w : List Bool) := w.length+1+(w.all id).toNat
def First (c : Clock) (j h : Nat) (w : List Bool) :=
  ¬∃ m,m<age j w ∧ Echo c (j+h) m (age j w)

theorem formula (j h : Nat) (w : List Bool) :
    count (j+h) (age j w)=(body w+2)/2^h := by
  rw [count,age,Nat.add_assoc,Nat.pow_add,
    Nat.mul_div_mul_left _ _ (Nat.two_pow_pos j),Nat.pow_succ',←Nat.div_div_eq_div_mul,
    show (2*body w+5)/2=body w+2 by omega]

theorem many (j h : Nat) (w : List Bool) (l : h≤w.length) :
    2^(w.length-h)≤count (j+h) (age j w) := by
  rw [formula,Nat.le_div_iff_mul_le (Nat.two_pow_pos h),←Nat.pow_add,Nat.sub_add_cancel l]
  have := (bounds w).1
  omega

theorem saturated (w : List Bool) :
    body w+2=2^(w.length+1) ↔ w.all id=true := by
  induction w with
  | nil => decide
  | cons b w ih =>
    rw [body,List.length_cons,Nat.pow_succ 2 (w.length+1)]
    cases b
    · have := (bounds w).2
      simp [Bool.toNat]
      omega
    simp [Bool.toNat,←ih]
    omega

theorem precision (c : Clock) (j h : Nat) (w : List Bool) :
    First c j h w ↔ depth w≤h := by
  rw [First,earliest,formula,Nat.div_eq_zero_iff_lt (Nat.two_pow_pos h),depth]
  cases u : w.all id with
  | false =>
    have z : body w+2<2^(w.length+1) := by
      have := (bounds w).2
      have : body w+2≠2^(w.length+1) := fun e => by
        have := (saturated w).mp e
        rw [u] at this
        contradiction
      omega
    change body w+2<2^h ↔ w.length+1≤h
    constructor
    · intro v
      have g : 2^w.length<2^h := Nat.lt_of_le_of_lt (bounds w).1 (by omega)
      exact (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp g
    exact fun l => Nat.lt_of_lt_of_le z (Nat.pow_le_pow_right (by decide) l)
  | true =>
    rw [(saturated w).mpr u,Nat.pow_lt_pow_iff_right (by decide)]
    exact Iff.rfl

theorem padded (c : Clock) (j h : Nat) (w : List Bool) :
    First c j h (w++[false]) ↔ w.length+2≤h := by
  rw [precision,depth]
  simp

theorem afterLaunch {c : Clock} {j h m : Nat} {v w : List Bool}
    (gap : v.length+3≤j) (l : m≤age j w) (e : Echo c (j+h) m (age j w)) :
    age 0 v<m := by
  obtain ⟨k,rfl⟩ := priorOdd (binary j w) l e
  have p := Nat.pow_le_pow_right (by decide : 0<2) gap
  rw [show v.length+3=v.length+1+2 by omega,Nat.pow_add,
    show (2:Nat)^2=4 from rfl] at p
  have z := (bounds v).2
  have u := Nat.two_pow_pos (v.length+1)
  have d := Nat.le_mul_of_pos_right (2^j) (by omega : 0<2*k+1)
  rw [age,Nat.pow_zero,Nat.one_mul]
  omega

end Rule30.ForwardLoom.Bobbin.Guard
