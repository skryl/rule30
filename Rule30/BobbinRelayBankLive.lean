import Rule30.BobbinRelayBankOrbit

/-!
All register words are attainable. Old values carry independent information
at every tick, even between checkpoints. A separate diagnostic result
allows replacing any subset of the old bits in a copy of the orbit.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Bank
open Pulse
set_option Elab.async false

def load (a : Nat → Bool) (n : Nat) (i : Nat) :=
  a i ^^ (if i=n then false else a (i+1))

theorem fill (a : Nat → Bool) (n : Nat) (i d : Nat) (sum : i+d=n) :
    scan (broadcast (load a n)) i (d+1) = a i := by
  induction d generalizing i with
  | zero =>
    simp only [Nat.add_zero] at sum
    subst i
    simp [scan,act,broadcast,load]
  | succ d ih =>
    rw [scan,ih (i+1) (by omega),act,broadcast,load,if_neg (show i≠n by omega)]
    cases a i <;> cases a (i+1) <;> rfl

/-- All 2^(n+1) possible simultaneous readings. A chosen sequence of
independent input commands also works, without taking differences. -/
theorem full (a : Nat → Bool) {n N : Nat} (h : n < N) (i : Nat) (le : i ≤ n) :
    Crossing (program (broadcast (load a n)) N) i n = a i := by
  rw [finite _ le h,show n+1-i=n-i+1 by omega]
  exact fill _ _ _ _ (by omega)

/-- x and y may only differ at the first k register sites in row t. -/
def On (x y : Row) (t k : Nat) :=
  ∀ j, x j ≠ y j → ∃ i < k, port i+t = j

/-- The rightmost differing ray cannot be lost. No restriction is
placed on the elapsed time, the gaps or the surrounding row. -/
theorem inject {x y : Row} {t u k : Nat} (loc : On x y t k)
    (equal : ∀ i < k, cell x u (port i+t) = cell y u (port i+t)) : x=y := by
  induction k with
  | zero =>
    funext j
    by_cases h : x j = y j
    · exact h
    obtain ⟨_,bad,_⟩ := loc _ h
    omega
  | succ k ih =>
    have high : ∀ j, port k+t < j → x j = y j := by
      intro j hj
      by_cases h : x j = y j
      · exact h
      obtain ⟨i,hi,e⟩ := loc _ h
      have := before (show i ≤ k by omega)
      omega
    have here : x (port k+t) = y (port k+t) := by
      by_cases h : x (port k+t) = y (port k+t)
      · exact h
      exact False.elim (live h high u (equal _ (by omega)))
    apply ih _ (fun i hi => equal i (by omega))
    intro j bad
    obtain ⟨i,hi,e⟩ := loc j bad
    have ne : i ≠ k := by
      intro eq
      subst i j
      exact bad here
    exact ⟨i,by omega,e⟩

/-- An ordinary run with k arbitrary initial data bits and the same
continuation for all settings. No two data words coalesce, even in
the simultaneous projection onto just these k rays. -/
theorem independent {p q : Nat → Bool} {k : Nat} (common : ∀ i ≥ k, p i=q i)
    (t : Nat) (equal : ∀ i < k, cell (feed (broadcast p)) t (port i) =
      cell (feed (broadcast q)) t (port i)) : p=q := by
  have loc (N : Nat) : On (program (broadcast p) N) (program (broadcast q) N) 0 k := by
    induction N with
    | zero => intro j h; exact False.elim (h rfl)
    | succ n ih =>
      intro j h
      simp only [program] at h
      by_cases r : port n ≤ j
      · rw [if_pos r,if_pos r] at h
        have lo : n < k := by
          by_cases le : k ≤ n
          · exact False.elim (h (by rw [broadcast,broadcast,common n le]))
          omega
        have e : j=port n := by
          by_cases e : j=port n
          · exact e
          exact False.elim (h (by simp [card,broadcast,show j-port n ≠ 0 by omega]))
        exact ⟨n,lo,by omega⟩
      rw [if_neg r,if_neg r] at h
      exact ih _ h
  have global : On (feed (broadcast p)) (feed (broadcast q)) 0 k :=
    fun j h => loc (j.toNat+1) j h
  have rows := inject (u:=t) global (by simpa using equal)
  funext i
  have e := congrFun rows (port i)
  have hi : port i < port (i+1) := by have := (separation i).1; omega
  rw [take _ _ _ hi,take _ _ _ hi,(literal _ (Nat.lt_succ_self i)).1,
    (literal _ (Nat.lt_succ_self i)).1] at e
  simpa [broadcast] using e

/-- A diagnostic replacement of any or all current registers. -/
def replace (x : Row) (t : Nat) (a : Nat → Bool) : Nat → Row
  | 0 => x
  | n+1 => fun j => if j=port n+t then a n else replace x t a n j

theorem replaced (x : Row) (t : Nat) (a : Nat → Bool) {k i : Nat} (hi : i < k) :
    replace x t a k (port i+t) = a i := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases e : i=k
    · subst i
      simp [replace]
    have lt : i < k := by omega
    have d := before (show i+1 ≤ k by omega)
    have s := (separation i).1
    simp only [replace,if_neg (show port i+t ≠ port k+t by omega),ih lt]

theorem isolated (x : Row) (t : Nat) (a : Nat → Bool) (k : Nat) :
    On (replace x t a k) x t k := by
  induction k with
  | zero => intro _ h; exact False.elim (h rfl)
  | succ k ih =>
    intro j h
    by_cases e : j=port k+t
    · exact ⟨k,by omega,e.symm⟩
    simp only [replace,if_neg e] at h
    obtain ⟨i,l,r⟩ := ih j h
    exact ⟨i,by omega,r⟩

/-- The whole previously written vector has a causal effect on every
subsequent reading. Other sites in each copy include all the real,
unconsumed program and the earlier evolution's debris. -/
theorem diagnostic (x : Row) (a b : Nat → Bool) (t k u : Nat)
    (equal : ∀ i < k,
      run (replace (run x t) t a k) u (port i+t+u) =
      run (replace (run x t) t b k) u (port i+t+u)) : ∀ i < k, a i=b i := by
  have loc : On (replace (run x t) t a k) (replace (run x t) t b k) t k := by
    intro j h
    by_cases e : replace (run x t) t a k j = run x t j
    · exact isolated _ _ b _ _ (fun r => h (e.trans r.symm))
    exact isolated _ _ a _ _ e
  have rows := inject (u:=u) loc equal
  intro i hi
  exact (replaced _ _ a hi).symm.trans ((congrFun rows _).trans (replaced _ _ b hi))

end Rule30.ForwardLoom.Bobbin.Relay.Bank
