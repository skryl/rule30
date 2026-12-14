import Rule30.TransitTimeBits

/-!
Recover a control sequence from its action table. At a prescribed
word length n, width 2n suffices. One more cell allows comparison
with any shorter control word.
-/
namespace Rule30.Transit.Integrals
open Arithmetic

theorem gap_far (i : Nat) (x : Tape) (u v : Word) (r : Nat)
    (len : u.length = v.length) (lt : u.length ≤ r) :
    gap i r u x v x = false := by
  induction u using append_induct generalizing v r with
  | nil =>
    have e : v = [] := List.length_eq_zero_iff.mp len.symm
    simp [e,gap]
  | snoc u s ih =>
    rcases List.eq_nil_or_concat v with rfl|⟨v,t,rfl⟩
    · simp at len
    simp only [List.concat_eq_append,List.length_append,List.length_singleton] at len lt ⊢
    cases r with
    | zero => omega
    | succ r =>
      rw [gap_tick,ih v (r+1) (by omega) (by omega),ih v r (by omega) (by omega)]
      rfl

/-- A difference created on the first tick can be detected after
r more ticks at order r. All later contributions cancel. -/
theorem gap_first (i : Nat) (x : Tape) (s t : Signal) (u v : Word)
    (len : u.length = v.length) :
    gap i u.length (s::u) x (t::v) x = (act s x i ^^ act t x i) := by
  induction u using append_induct generalizing v with
  | nil =>
    have e : v = [] := List.length_eq_zero_iff.mp len.symm
    subst v
    exact gap_zero _ _ _ _ _
  | snoc u a ih =>
    rcases List.eq_nil_or_concat v with rfl|⟨v,b,rfl⟩
    · simp at len
    simp only [List.concat_eq_append,List.length_append,List.length_singleton] at len ⊢
    have e : u.length = v.length := by omega
    rw [← List.cons_append,← List.cons_append,gap_tick,
      gap_far _ _ _ _ _ (by simp [e]) (by simp),ih v e,Bool.false_xor]

/-- The two signals with first component true have the same action. -/
def canonical (s : Signal) : Signal := (s.1, !s.1 && s.2)

theorem canonical_single (m : Nat) (s : Signal) : Equivalent m [s] [canonical s] := by
  rcases s with ⟨a,b⟩
  cases a <;> cases b <;> first | exact Equivalent.refl _ _ | exact (equivalentKey m).symm

theorem canonical_word (m : Nat) (w : Word) : Equivalent m w (w.map canonical) := by
  induction w with
  | nil => exact Equivalent.refl _ _
  | cons s w ih =>
    exact ((canonical_single m s).append w).trans (ih.prepend [canonical s])

theorem first_signal {m : Nat} {u v : Word} {s t : Signal}
    (e : Equivalent m (s::u) (t::v)) (len : u.length = v.length) (width : 2*(u.length+1) ≤ m) :
    canonical s = canonical t := by
  have same (i : Nat) (hi : i ≤ 1) : act s zero.val i = act t zero.val i := by
    have q := gap_same (i:=i) (r:=u.length) e (by omega) zero.val
    rw [gap_first i zero.val s t u v len] at q
    exact (show ∀ a b : Bool, (a ^^ b) = false → a=b by decide) _ _ q
  have p : (s.1 || s.2) = (t.1 || t.2) := by
    simpa [act,zero,drive] using same 0 (by omega)
  have q : s.1 = t.1 := by simpa [act,zero,drive] using same 1 (by omega)
  exact (show ∀ a b c d : Bool, (a || b) = (c || d) →
    a = c → canonical (a,b) = canonical (c,d) by decide) s.1 s.2 t.1 t.2 p q

theorem recover {m : Nat} {u v : Word} (e : Equivalent m u v)
    (len : u.length = v.length) (width : 2*u.length ≤ m) :
    u.map canonical = v.map canonical := by
  induction u generalizing v with
  | nil =>
    rw [List.length_eq_zero_iff.mp len.symm]
  | cons s u ih =>
    cases v with
    | nil => simp at len
    | cons t v =>
      simp only [List.length_cons] at len width
      have eq : u.length = v.length := by omega
      have c := first_signal e eq width
      have p : Equivalent m [s] [t] := by
        apply (canonical_single m s).trans
        rw [c]
        exact (canonical_single m t).symm
      have q : Equivalent m u v := ((p.append u).symm.trans e).cancel
      rw [List.map_cons,List.map_cons,c,ih q eq (by omega)]

theorem lengths {m : Nat} {u v : Word} (e : Equivalent m u v)
    (a : 2*u.length < m) (b : 2*v.length < m) : u.length = v.length := by
  apply Nat.eq_of_testBit_eq
  intro h
  by_cases lt : 2^(h+1) < m
  · exact testBit_eq e lt
  rw [Nat.pow_succ] at lt
  rw [Nat.testBit_lt_two_pow (by omega : u.length < 2^h),
      Nat.testBit_lt_two_pow (by omega : v.length < 2^h)]

theorem faithful {m : Nat} {u v : Word} (a : 2*u.length < m) (b : 2*v.length < m) :
    Equivalent m u v ↔ u.map canonical = v.map canonical := by
  refine ⟨fun e => recover e (lengths e a b) (by omega),fun h => ?_⟩
  apply (canonical_word m u).trans
  rw [h]
  exact (canonical_word m v).symm

theorem all_widths (u v : Word) :
    (∀ m, Equivalent m u v) ↔ u.map canonical = v.map canonical := by
  constructor
  · intro p
    exact (faithful (m:=2*u.length+2*v.length+1) (by omega) (by omega)).mp (p _)
  · intro p m
    apply (canonical_word m u).trans
    rw [p]
    exact (canonical_word m v).symm

end Rule30.Transit.Integrals
