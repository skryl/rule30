import Rule30.BobbinLogicReturnUniformReachResult
import Rule30.BobbinLogicReturnUniformBit

/-!
After separating the counts, a common suffix can program any finite
sequence of observations on every subsequent sweep. The raw population
unit is fixed. The bit stream below is specified on counts below 5^k.
-/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Uniform.Reach
open Action (act rep)
open Branch (Same)
set_option Elab.async false

variable {p : Digit} {l w c v m : Tape} {k n : Nat}

theorem Distinguish.addPrefix (g : Distinguish k n p l w c) (z : Same n m []) :
    Distinguish k n p (m++l) w c := by
  have f (a : Nat) : agree (setup p (m++l) w c a) (setup p l w c a) n := by
    intro j e
    have b : Same j (m++l++rep w a++c) (l++rep w a++c) := by
      intro s r
      simp only [Action.append,z.smaller e _ r,Action.none]
    have t := congrArg State.write (Block.follows p _ _ _ b)
    exact t
  intro a b e
  exact g a b (fun i z => ((f a i z).symm.trans (e i z)).trans (f b i z))

/-- Precision only on the finite address set is needed from here. -/
def Split (k n : Nat) (p : Digit) (l w c : Tape) :=
  ∀ x y, x<5^k → y<5^k → agree (setup p l w c x) (setup p l w c y) n → x=y

theorem Distinguish.split (g : Distinguish k n p l w c) : Split k n p l w c := by
  intro x y a b h
  have e := g x y h
  rwa [Nat.mod_eq_of_lt a,Nat.mod_eq_of_lt b] at e

def Predict (k n h : Nat) (m : Tape) (p : Digit) (l w c : Tape) (f : Nat → Nat → Bool) :=
  ∀ j, j<h → ∀ x, x<5^k →
    Head (lead m (setup p l w c x) (n+j+3)) (f j x)

theorem stream (s : Split k n p l w c) (m : Tape) (f : Nat → Nat → Bool) (h : Nat) :
    ∃ u, Split k n p l w (c++u) ∧ Predict k n h m p l w (c++u) f := by
  induction h with
  | zero => exact ⟨[],by simpa using s,fun _ e => False.elim (by omega)⟩
  | succ h ih =>
    obtain ⟨a,b,d⟩ := ih
    let q : Nat → State := fun i => setup p l w (c++a) (i % 5^k)
    have z : Consistent (n+h+2) q (fun i => f h (i % 5^k)) := by
      intro x y g
      have e : agree (q x) (q y) (n+h+2) := agree.of_address rfl g
      have t : x % 5^k = y % 5^k :=
        b _ _ (Nat.mod_lt _ (Nat.pow_pos (by decide))) (Nat.mod_lt _ (Nat.pow_pos (by decide)))
          (fun i j => e i (by omega))
      simp only [q,t,and_self]
    obtain ⟨v,r,u⟩ := driver m (fun _ _ => rfl) z
    have state (x : Nat) (e : x<5^k) : setup p l w (c++(a++v)) x = extend (q x) v := by
      simp [extend,q,setup,Nat.mod_eq_of_lt e,List.append_assoc]
    have same (x : Nat) (e : x<5^k) :
        agree (setup p l w (c++(a++v)) x) (setup p l w (c++a) x) (n+h+2) := by
      rw [state _ e]
      simpa only [q,Nat.mod_eq_of_lt e] using r x
    refine ⟨a++v,?_,?_⟩
    · intro x y e g t
      exact b x y e g fun i j =>
        ((same x e i (by omega)).symm.trans (t i j)).trans (same y g i (by omega))
    intro j e x t
    by_cases y : j=h
    · rw [y,state _ t]
      simpa only [Nat.mod_eq_of_lt t] using u x
    rw [lead_eq m (same x t) _ (by omega)]
    exact d j (by omega) x t

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Uniform.Reach
