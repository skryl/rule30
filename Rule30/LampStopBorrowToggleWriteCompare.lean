import Rule30.LampStopBorrowToggleWriteMath

/-!
Addition overflow and unsigned comparison are stationary alarms.
A single instruction after the arithmetic block tests the last
carry or borrow. No other date can report a positive answer.
-/
namespace Rule30.LampStop.Borrow.Toggle.Write.Arithmetic
set_option Elab.async false
set_option maxHeartbeats 1000000

variable {u v : List Op} {x : Row} {s sub : Bool} {t w a b : Nat}

def flag (sub : Bool) (w a b : Nat) (s : Bool) : Prop :=
  if sub then a<b+s.toNat else 2^w≤a+b+s.toNat

theorem compare (h : Fits x (Finite.install (u ++ block sub w a b ++ v) s))
    (p : a<2^w) (q : b<2^w) :
    carry x (u.length+w)=true ↔ flag sub w a b (carry x u.length) := by
  have z := range sub x u.length w
  cases sub
  · have g := add h (Nat.le_refl w)
    rw [Nat.mod_eq_of_lt p,Nat.mod_eq_of_lt q] at g
    rw [flag,if_neg (by decide)]
    cases e : carry x (u.length+w) <;> rw [e] at g <;>
      simp only [Bool.toNat_false,Bool.toNat_true,Nat.mul_zero,Nat.mul_one] at g <;> simp <;> omega
  have g := subtract h (Nat.le_refl w)
  rw [Nat.mod_eq_of_lt p,Nat.mod_eq_of_lt q] at g
  rw [flag,if_pos rfl]
  cases e : carry x (u.length+w) <;> rw [e] at g <;>
    simp only [Bool.toNat_false,Bool.toNat_true,Nat.mul_zero,Nat.mul_one] at g <;> simp <;> omega

def check (sub : Bool) (w a b : Nat) := block sub w a b ++ [.read]

theorem single (l : t<(check sub w a b).length) :
    (check sub w a b)[t]=.read ↔ t=w := by
  unfold check at *
  by_cases z : t<w
  · rw [List.getElem_append_left (by simp;omega)]
    simp [block,show t≠w by omega]
  have e : t=w := by simp at l;omega
  rw [List.getElem_append_right (by simp;omega)]
  simp [e]

theorem exact_time (h : Fits x (Finite.install (check sub w a b) s))
    (p : a<2^w) (q : b<2^w) (t : Nat) :
    Probe.detector.fires (run x t) ↔ t=288*w+96 ∧ flag sub w a b s := by
  have f : carry x w=true ↔ flag sub w a b s := by
    have z := compare (u:=[]) (v:=[.read]) (s:=s) (sub:=sub) (a:=a) (b:=b) (w:=w) h p q
    rw [List.length_nil,Nat.zero_add,show carry x 0=s by
      rw [carry,Finite.raw h _ (by omega)];rfl] at z
    exact z
  rw [Finite.exact_time h,←f]
  constructor
  · rintro ⟨n,l,r,m,d⟩
    have z := (single l).mp m
    subst n
    exact ⟨r,d⟩
  rintro ⟨r,d⟩
  have l : w<(check sub w a b).length := by simp [check]
  exact ⟨w,l,r,(single l).mpr rfl,d⟩

theorem less (h : Fits x (Finite.install (check true w a b) false))
    (p : a<2^w) (q : b<2^w) (t : Nat) :
    Probe.detector.fires (run x t) ↔ t=288*w+96 ∧ a<b := exact_time h p q t

theorem zero (h : Fits x (Finite.install (check true w a 0) true))
    (p : a<2^w) (t : Nat) :
    Probe.detector.fires (run x t) ↔ t=288*w+96 ∧ a=0 := by
  rw [exact_time h p (by omega),flag,if_pos rfl,Bool.toNat_true]
  omega

end Rule30.LampStop.Borrow.Toggle.Write.Arithmetic
