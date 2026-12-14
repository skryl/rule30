import Rule30.Controlled

/-!
A free-control program for any function of the first n inputs.
The target has index n+2. The two intervening bits may take any
initial values and are restored, as are all other bits except the
target. The scratch count is independent of the function.
-/
namespace Rule30.Controlled
open Arithmetic

namespace Compact

variable {i : Nat} {f : Test}

def part (f : Test) (i : Nat) (b : Bool) : Test :=
  fun x => f (put x i (x i ^^ b))

theorem small_part (s : Small (i+1) f) (b : Bool) : Small i (part f i b) := by
  intro x y e
  apply s
  intro j hj
  by_cases h : j=i
  · subst j
    simp [Bool.xor_assoc]
  · rw [put_other h,put_other h]
    exact e _ (by omega)

def slope (f : Test) (i : Nat) : Test := fun x => part f i false x ^^ part f i true x

theorem small_slope (s : Small (i+1) f) : Small i (slope f i) := by
  intro x y h
  unfold slope
  rw [small_part s _ _ _ h,small_part s true _ _ h]

def offset (f : Test) (i : Nat) : Test := fun x => f x ^^ (past i x && slope f i x)

theorem small_offset (s : Small (i+1) f) : Small i (offset f i) := by
  have law (x : Tape) (a : Bool) :
      offset f i (put x i a) = offset f i x := by
    unfold offset
    rw [(small_slope s).put_eq _ _ (by omega),past_put]
    cases a with
    | false =>
      have k : put x i false = x := by
        funext j
        simp [put]
      rw [k,Bool.xor_false]
    | true =>
      have t (b : Bool) (q : x i = b) :
          part f i b x = f x ∧ part f i (!b) x = f (put x i true) := by
        have k : put x i false = x := by
          funext j
          simp [put]
        simp only [part,q,Bool.xor_self,k]
        cases b <;> simp
      have u := t (x i) rfl
      have z : slope f i x = (f x ^^ f (put x i true)) := by
        unfold slope
        cases q : x i <;> rw [q] at u
        · simp only [Bool.not_true,Bool.not_false] at u;rw [u.1,u.2]
        · rw [Bool.xor_comm];simp only [Bool.not_true,Bool.not_false] at u;rw [u.1,u.2]
      rw [z]
      exact (show ∀ a b c : Bool, (b ^^ ((c ^^ true) && (a ^^ b))) =
        (a ^^ (c && (a ^^ b))) by decide) _ _ _
  intro x y e
  let a := x i ^^ y i
  have z : Agree (i+1) (put x i a) y := by
    intro j hj
    by_cases h : j=i
    · subst j
      simp [a,Bool.xor_assoc]
    rw [put_other h]
    exact e _ (by omega)
  rw [← law x a]
  unfold offset
  rw [s _ _ z,past_small (Nat.lt_succ_self i) _ _ z,
    (small_slope s).put_eq _ _ (Nat.le_refl _),small_slope s _ _ e]

def compile : (n : Nat) → (f : Test) → Small n f → Program (gate (n+2) f)
  | 0, f, s =>
    let q : Program (gate 2 (fun _ => f (fun _ => false))) :=
      if h : f (fun _ => false) = true then by rw [h];exact (stage _).x
      else by
        rw [Bool.eq_false_iff.mpr h]
        exact idle.as (fun x => by funext i;simp [gate,put])
    q.as (fun x => by
      unfold gate
      rw [s (fun _ => false) x (fun _ lt => by omega)])
  | n+1, f, s =>
    let t := compile n (slope f n) (small_slope s)
    let b := compile n (offset f n) (small_offset s)
    let u := difference t (cross (stage (n+1))) (by omega)
      ((small_slope s).mono (by omega)) mix_small
      (r:=fun x => past n x && slope f n x) (fun x => by
        simp only [mix,bit,put_here,(past_small (Nat.lt_succ_self n)).put_eq x _ (by omega : n+1≤n+2)]
        cases past n x <;> cases x (n+2) <;> cases slope f n x <;> rfl)
    let j := jump b (copy (n+2) (n+3) (by omega)) (by omega)
      ((small_offset s).mono (by omega))
    plus j u ((past_small (by omega)).both ((small_slope s).mono (by omega)))
      (fun x => by simp [offset,Bool.xor_assoc])

theorem computes (n : Nat) (f : Test) (s : Small n f) (m : Nat) (x : Tape) (i : Nat)
    (hi : i < m) :
    scan ((compile n f s).word m) x i =
      if i = n+2 then x i ^^ f x else x i :=
  (compile n f s).correct m x i hi

end Compact
end Rule30.Controlled
