import Rule30.QuickLibraryChainRoute

/-!
The register contains raw bits at all subsequent levels. Its first
n bits determine the visit number modulo 2^n, in both directions.
Consequently consuming the first bit and passing to its child
preserves a reversible encoding of the entire remaining word.
-/
namespace Rule30.Quick.Seven.Library.Chain
open Braid

theorem power (e i : Nat) : span (e+i)=2^i*span e := by
  rw [span,span,Nat.pow_add,←Nat.mul_assoc,Nat.mul_comm]

theorem Levels.lower {x : Row} (h : Levels x) (e : Nat) {i n : Nat} (lt : i<n) :
    ray x (e+n)<ray x (e+i) := by
  have a := h.depth (e+i) (n-i)
  rw [show e+i+(n-i)=e+n by omega] at a
  omega

namespace Stage

def memory (c : Stage) (x : Row) (m i : Nat) :=
  moving x (c.load m) (ray x (c.level+i))

def Same (c : Stage) (x : Row) (m k n : Nat) :=
  ∀ i<n, c.memory x m i=c.memory x k i

def number (c : Stage) (x : Row) (w : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 =>
    let m := c.number x w n
    if c.memory x m n=w n then m else m+2^n

variable {x : Row} (c : Stage) (h : Levels x) {i n : Nat}

theorem beat (n m : Nat) : c.load (m+2^n)=span (c.level+n)+c.load m := by
  rw [power,load,load,slot,slot,Nat.add_mul,period]
  omega

include h

theorem flips (m i : Nat) : c.memory x (m+2^i) i=(!c.memory x m i) := by
  rw [memory,beat,(h _).inverts]
  rfl

theorem stays (m : Nat) (lt : i<n) :
    c.memory x (m+2^n) i=c.memory x m i := by
  rw [memory,beat]
  exact ((Flip.later (h _) (c.load m)).2 _ (h.lower _ lt)).symm

theorem realizes (w : Nat → Bool) (n : Nat) :
    c.number x w n<2^n ∧ ∀ i<n, c.memory x (c.number x w n) i=w i := by
  induction n with
  | zero => exact ⟨by rw [number];decide,fun i hi => by omega⟩
  | succ n ih =>
    rw [number,Nat.pow_succ]
    split
    next e =>
      refine ⟨by omega,?_⟩
      intro i li
      by_cases b : i=n
      · exact b.symm ▸ e
      exact ih.2 _ (by omega)
    next e =>
      refine ⟨by omega,?_⟩
      intro i li
      by_cases b : i=n
      · subst i
        rw [c.flips h]
        cases u : c.memory x (c.number x w n) n <;> cases v : w n <;> simp [u,v] at e ⊢
      rw [c.stays h _ (by omega)]
      exact ih.2 _ (by omega)

theorem residue (m n : Nat) : c.Same x (m%2^n) m n := by
  have again (j : Nat) (i : Nat) (lt : i<n) :
      c.memory x (m%2^n+j*2^n) i=c.memory x (m%2^n) i := by
    induction j with
    | zero => simp [Nat.mod_one]
    | succ j ih =>
      rw [Nat.succ_mul,←Nat.add_assoc,c.stays h _ lt]
      exact ih
  intro i lt
  have u := again (m/2^n) i lt
  rw [Nat.mul_comm (m/2^n),Nat.mod_add_div] at u
  exact u.symm

omit h in
private theorem half (m n : Nat) :
    m%2^(n+1)=m%2^n ∨ m%2^(n+1)=m%2^n+2^n := by
  rw [Nat.pow_succ]
  have l := Nat.mod_lt m (Nat.mul_pos (Nat.two_pow_pos n) (by decide : 0<2))
  have u : m%(2^n*2)%2^n=m%2^n := Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right _ _)
  by_cases a : m%(2^n*2)<2^n
  · rw [Nat.mod_eq_of_lt a] at u
    exact .inl u
  rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)] at u
  exact .inr (by omega)

theorem decode (m n : Nat) : c.number x (c.memory x m) n=m%2^n := by
  induction n with
  | zero => simp [number,Nat.mod_one]
  | succ n ih =>
    have u := c.residue h m (n+1) n (by omega)
    rw [number]
    rw [ih]
    rcases half m n with e|e
    · rw [e] at u ⊢
      rw [if_pos u]
    rw [e,c.flips h] at u
    rw [if_neg (by rw [←u];simp),e]

theorem same (m k n : Nat) : c.Same x m k n ↔ m%2^n=k%2^n := by
  constructor
  · intro e
    induction n with
    | zero => simp [Nat.mod_one]
    | succ n ih =>
      have g := ih (fun i hi => e i (by omega))
      rw [←c.decode h m,←c.decode h k,number,number]
      rw [c.decode h,c.decode h,g,e n (by omega)]
  intro e i lt
  have u := c.residue h m n i lt
  rw [e] at u
  exact u.symm.trans (c.residue h k n i lt)

omit h in
private theorem reduced (m n : Nat) : m%2^(n+1)=2*((m/2)%2^n)+m%2 := by
  rw [Nat.pow_succ,Nat.mul_comm]
  have u := Nat.mod_lt (m/2) (Nat.two_pow_pos n)
  have v := Nat.mod_add_div (m/2) (2^n)
  have e : m=2*((m/2)%2^n)+m%2+2*2^n*(m/2/2^n) := by
    rw [Nat.mul_assoc 2 (2^n)]
    omega
  conv => lhs;arg 1;rw [e]
  rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)]

theorem consume (m k n : Nat) :
    c.Same x m k (n+1) ↔ c.read x m=c.read x k ∧
      (c.child x (c.read x m)).Same x (m/2) (k/2) n := by
  rw [c.same h,(c.child _ _).same h,reduced m,reduced k]
  constructor
  · intro e
    have parity : m%2=k%2 := by omega
    exact ⟨(c.same h m k 1).mpr parity 0 (by decide),by omega⟩
  rintro ⟨e,tail⟩
  have a := c.branch h m
  have b := c.branch h k
  rw [e] at a
  omega

end Stage
end Rule30.Quick.Seven.Library.Chain
