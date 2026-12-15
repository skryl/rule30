import Rule30.TwoSixValveLearnLower

/-!
On an actual calibrated Rule 30 trajectory the occurrence
detector attains the universal lower bound, including its
anchor symbol. Only the private state of one clock is counted.
-/
namespace Rule30.Two.Six.Valve.Learn.Lower
open Arithmetic (Tape)
open Ray.Field (Board Calibrated)

def detector (x : Tape) (w : Nat) : Device (List Bool) :=
  ⟨fun a => state x w a 0,fun t v => update v (x t)⟩

theorem observed (x : Tape) (w a k : Nat) :
    (detector x w).run a k=(state x w a k,clock x w a k) := by
  induction k with
  | zero =>
    rw [Device.run,clock]
    split <;> rfl
  | succ k ih =>
    rw [Device.run,ih]
    exact next_state x w a k

theorem attained {s : Board} (h : Calibrated s) (w B : Nat) :
    Exact (detector (Pipe.live s (s.tap (w-1))) w) (2^w) B := by
  intro a _ k l e
  rw [observed]
  change clock _ _ _ _=true ↔ _
  rw [clock_exact h]
  exact ⟨fun d => Nat.le_antisymm e (Nat.le_of_dvd l d),fun x => x.symm ▸ Nat.dvd_refl _⟩

theorem value_injective {xs ys : List Bool} (l : xs.length=ys.length)
    (e : value xs=value ys) : xs=ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => simp at l
    | cons y ys =>
      simp only [List.length_cons,Nat.succ.injEq] at l
      rw [value,value] at e
      have t : x=y := by
        cases x <;> cases y <;> simp only [Bool.toNat_true,Bool.toNat_false] at e <;> first | rfl | omega
      subst y
      rw [ih l (by omega)]

def encode (w : Nat) (xs : List Bool) : Fin (2^w) :=
  ⟨value xs%2^w,Nat.mod_lt _ (Nat.two_pow_pos _)⟩

theorem exact_width {d : Device (List Bool)} {w B n : Nat} (h : Exact d (2^w) B)
    (l : ∀ a k, (d.run a k).1.length=n) : w≤n := by
  apply bits h (encode n)
  intro i j _ _ g
  have t := congrArg Fin.val g
  unfold encode at t
  have p := bound (snap d (2^w) B i)
  have q := bound (snap d (2^w) B j)
  unfold snap at p q t ⊢
  rw [l] at p q
  apply value_injective (by rw [l,l])
  simpa only [Nat.mod_eq_of_lt p,Nat.mod_eq_of_lt q] using t

theorem optimal {s : Board} (h : Calibrated s) (w B : Nat) :
    let d := detector (Pipe.live s (s.tap (w-1))) w
    Exact d (2^w) B ∧ (∀ a k, (d.run a k).1.length=w) ∧
    ∀ (e : Device (List Bool)) (n : Nat), Exact e (2^w) B →
      (∀ a k, (e.run a k).1.length=n) → w≤n := by
  refine ⟨attained h w B,?_,fun _ _ t l => exact_width t l⟩
  intro a k
  rw [observed]
  exact latches _ _ _ _

end Rule30.Two.Six.Valve.Learn.Lower
