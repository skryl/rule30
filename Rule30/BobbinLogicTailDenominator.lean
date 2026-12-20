import Rule30.BobbinLogicTailFactor

/-! A transparent repeated population can expand by two or three,
but reversing either operation is impossible on the same unit.
The bound uses the order of the phase action, with no search limit. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Factor
open Action (rep below)
open Drift (Sends)
set_option Elab.async false

private theorem repSize (u : Tape) (n : Nat) : (rep u n).length=u.length*n := by
  induction n with
  | zero => simp [rep]
  | succ n ih => rw [rep,List.length_append,ih,Nat.mul_succ,Nat.add_comm]

/-- Replicating one input packet 5^|s| times is transparent even for
a single unit. Regroup the same source to compare its output lengths. -/
theorem denominator {s u v : Tape} {a b : Nat}
    (h : Sends s (rep u a) s (rep v b)) : a ∣ 5^s.length * (b*v.length) := by
  let k := 5^s.length
  have z : Sends s (rep u k) s (below (rep u k) s) := ⟨Action.order u s _ rfl,rfl⟩
  have f := (Scale.copies h k).2
  rw [←rep.mul,Nat.mul_comm a,rep.mul, (Scale.copies z a).2] at f
  have g := congrArg List.length f
  simp only [repSize] at g
  refine ⟨(below (rep u k) s).length,?_⟩
  rw [Nat.mul_comm a, Nat.mul_comm b, Nat.mul_comm (5^s.length)]
  exact g.symm

theorem repeated {s u : Tape} {a b : Nat}
    (h : Sends s (rep u a) s (rep u b)) (k : Nat) :
    Sends (rep s k) (rep u (a^k)) (rep s k) (rep u (b^k)) := by
  induction k with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih =>
    have first : Sends s (rep u (a^(k+1))) s (rep u (b*a^k)) := by
      rw [Nat.pow_succ,Nat.mul_comm,rep.mul,rep.mul]
      exact Scale.copies h _
    have last : Sends (rep s k) (rep u (b*a^k)) (rep s k) (rep u (b^(k+1))) := by
      rw [Nat.pow_succ,Nat.mul_comm b,rep.mul,rep.mul]
      exact Scale.copies ih _
    exact first.thenRun last

private theorem growth (d : Nat) (e : 1<d) (n : Nat) : n<d^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have a : d^n*2≤d^n*d := Nat.mul_le_mul_left _ e
    rw [Nat.pow_succ];omega

/-- A nontrivial divisor of the denominator cannot be coprime to
both five and the numerator. This applies to every nonempty encoding U. -/
theorem noRatio {s u : Tape} {a b d : Nat}
    (h : Sends s (rep u a) s (rep u b)) (w : u≠[])
    (large : 1<d) (factor : d ∣ a) (five : Nat.gcd d 5=1) (top : Nat.gcd d b=1) :
    False := by
  let k := u.length
  let t := (rep s k).length
  have f : d^k ∣ a^k := by
    obtain ⟨c,rfl⟩ := factor
    exact ⟨c^k,Nat.mul_pow ..⟩
  have e : d^k ∣ 5^t * (b^k*u.length) :=
    Nat.dvd_trans f (denominator (repeated h k))
  have z : d^k ∣ Nat.gcd (d^k) (5^t * (b^k*u.length)) := Nat.dvd_gcd (Nat.dvd_refl _) e
  rw [Nat.gcd_mul_right_right_of_gcd_eq_one (Nat.pow_gcd_pow_of_gcd_eq_one five),
      Nat.gcd_mul_right_right_of_gcd_eq_one (Nat.pow_gcd_pow_of_gcd_eq_one top)] at z
  have j := Nat.le_of_dvd (List.length_pos_iff.mpr w)
    (Nat.dvd_trans z (Nat.gcd_dvd_right _ _))
  exact Nat.not_lt_of_ge j (growth _ large _)

theorem noDivision {s u : Tape} {a : Nat}
    (w : u≠[]) (large : 1<a) (five : Nat.gcd a 5=1) :
    ¬Sends s (rep u a) s u := by
  intro h
  have q : Sends s (rep u a) s (rep u 1) := by simpa [rep] using h
  exact noRatio q w large (Nat.dvd_refl _) five (Nat.gcd_one_right a)

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Factor
