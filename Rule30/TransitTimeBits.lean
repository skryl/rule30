import Rule30.TransitIntegrals
import Rule30.TransitDegree
import Rule30.TransitOrbit

/-!
A clock in the action table. The temporal sums of the constant one
are the entries of Pascal's triangle modulo two. Reading the columns
at powers of two recovers the binary digits of the elapsed time.
-/
namespace Rule30.Transit.Integrals
open Arithmetic

def pascal : Nat → Nat → Bool
  | 0, _ => true
  | _+1, 0 => false
  | i+1, t+1 => pascal (i+1) t ^^ pascal i t

theorem earlier {t j : Nat} (h : t < j) : pascal j t = false := by
  induction t generalizing j with
  | zero => cases j <;> first | rfl | omega
  | succ t ih =>
    cases j with
    | zero => omega
    | succ j => rw [pascal,ih (by omega),ih (by omega),Bool.xor_self]

theorem one_difference (i : Nat) : Time.change (pascal (i+1)) = pascal i := by
  funext t
  rw [Time.change,pascal]
  exact (show ∀ a b : Bool, ((a ^^ b) ^^ a) = b by decide) _ _

theorem repeated (i j : Nat) : Time.diff (pascal (i+j)) j = pascal i := by
  induction j with
  | zero => rfl
  | succ j ih => rw [← Nat.add_assoc,Time.diff_one,one_difference,ih]

theorem binary (h t : Nat) : pascal (2^h) t = t.testBit h := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases lt : t < 2^h
    · rw [earlier lt,Nat.testBit_lt_two_pow lt]
    have pos : 0 < 2^h := by exact Nat.pow_pos (by decide)
    let s := t-2^h
    have e : s+2^h=t := by unfold s;omega
    have v := Time.frobenius h (pascal (2^h)) s
    rw [show Time.diff (pascal (2^h)) (2^h) = pascal 0 by
      simpa using repeated 0 (2^h),e,ih s (by unfold s;omega),pascal] at v
    have u : t.testBit h = !s.testBit h := by
      rw [← e,Nat.testBit_to_div_mod,Nat.testBit_to_div_mod,Nat.add_div_right _ pos]
      apply Bool.eq_iff_iff.mpr
      simp
      omega
    rw [u]
    exact (show ∀ a b : Bool, true = (a ^^ b) → a = !b by decide) _ _ v

theorem append_induct {P : Word → Prop} (nil : P [])
    (snoc : ∀ w s, P w → P (w++[s])) (w : Word) : P w := by
  have aux (n : Nat) : ∀ z : Word, z.length = n → P z := by
    induction n with
    | zero =>
      intro z h
      rw [List.length_eq_zero_iff.mp h]
      exact nil
    | succ n ih =>
      intro z h
      rcases List.eq_nil_or_concat z with rfl|⟨v,s,rfl⟩
      · simp at h
      rw [List.concat_eq_append]
      apply snoc
      apply ih
      simpa using h
  exact aux _ w rfl

/-- Two initial tapes differing at the first observed cell form
the constant time series one at order zero. -/
theorem record (i : Nat) (x : Tape) (w : Word) (r : Nat) :
    gap i r w x w (flip x i) = pascal r w.length := by
  induction w using append_induct generalizing r with
  | nil =>
    cases r with
    | zero => rw [gap_zero,changed,Bool.xor_not,Bool.xor_self,pascal];rfl
    | succ r => exact gap_start _ _ _ _
  | snoc w s ih =>
    cases r with
    | zero => rw [gap_zero,changed,Bool.xor_not,Bool.xor_self,pascal];rfl
    | succ r => rw [gap_tick,ih,ih,List.length_append,List.length_singleton,pascal]

theorem digit (i h : Nat) (x : Tape) (w : Word) :
    gap i (2^h) w x w (flip x i) = w.length.testBit h := by
  rw [record,binary]

theorem testBit_eq {m h : Nat} {u v : Word} (e : Equivalent m u v) (le : 2^(h+1) < m) :
    u.length.testBit h = v.length.testBit h := by
  have a : 0 + 2*2^h < m := by rw [Nat.pow_succ] at le;omega
  rw [← digit 0 h zero.val,← digit 0 h zero.val]
  unfold gap
  rw [read_eq e a, read_eq e a]

/-- Any two words acting alike on 2^h + 1 cells agree in length modulo 2^h. -/
theorem length_mod {m h : Nat} {u v : Word} (e : Equivalent m u v) (le : 2^h < m) :
    u.length % 2^h = v.length % 2^h := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow]
  by_cases lt : j < h
  · rw [testBit_eq (h:=j) e (Nat.lt_of_le_of_lt
      (Nat.pow_le_pow_right (by decide : 0 < 2) lt) le)]
  simp [lt]

theorem path_length (x : X) (t : Nat) : (path x t).length = t := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih => simp [path,ih]

theorem path_mod {m h t : Nat} {x : X} {w : Word} (e : Equivalent m (path x t) w)
    (le : 2^h < m) : t % 2^h = w.length % 2^h := by
  simpa only [path_length] using length_mod e le

end Rule30.Transit.Integrals
