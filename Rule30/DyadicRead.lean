import Rule30.DyadicTower

/-!
Every prescribed word appears exactly once per dyadic cycle, even
when the observation time of each individual coordinate is shifted
separately. This permits independent operands at different stages
of one computation, with no change to the rule or to the seed.
-/
namespace Rule30.Dyadic
open Diagonal.Packets
open Ground (right)

abbrev Bits := Nat → Bool

def Same (n : Nat) (u v : Bits) := ∀ i<n, u i=v i

structure Cycle where
  read : Nat → Bits
  turn : ∀ m i, read (m+2^i) i=(!read m i)
  prior : ∀ m i, Same i (read (m+2^i)) (read m)

namespace Cycle
variable (c : Cycle)

def dial (u : Bits) : Nat → Nat
  | 0 => 0
  | n+1 =>
    let m := dial u n
    if c.read m n=u n then m else m+2^n

theorem small (u : Bits) (n : Nat) : c.dial u n < 2^n := by
  induction n with
  | zero => simp [dial]
  | succ n ih =>
    rw [dial,Nat.pow_succ]
    split <;> omega

theorem sees (u : Bits) (n : Nat) : Same n (c.read (c.dial u n)) u := by
  induction n with
  | zero => intro i hi;omega
  | succ n ih =>
    intro i hi
    rw [dial]
    split
    · rename_i e
      by_cases eq : i=n
      · rwa [eq]
      exact ih i (by omega)
    · rename_i e
      by_cases eq : i=n
      · rw [eq,c.turn]
        exact (show ∀ a b : Bool, a≠b → (!a)=b by decide) _ _ e
      exact (c.prior _ _ _ (by omega)).trans (ih i (by omega))

theorem unique (u : Bits) (n m : Nat) (small : m<2^n)
    (h : Same n (c.read m) u) : c.dial u n=m := by
  induction n generalizing m with
  | zero => rw [dial];simp at small;omega
  | succ n ih =>
    rw [Nat.pow_succ] at small
    rw [dial]
    by_cases lt : m<2^n
    · rw [ih _ lt (fun _ hi => h _ (by omega)),if_pos (h _ (by omega))]
    let k := m-2^n
    have eq : m=k+2^n := by unfold k;omega
    rw [eq] at h ⊢
    have p : Same n (c.read k) u := by
      intro j hj
      exact (c.prior k n j hj).symm.trans (h j (by omega))
    have f := h n (by omega)
    rw [c.turn] at f
    rw [ih _ (by unfold k;omega) p,if_neg]
    exact (show ∀ a b : Bool, (!a)=b → ¬a=b by decide) _ _ f

theorem periodic (m n k : Nat) : Same n (c.read (m+2^n*k)) (c.read m) := by
  induction k with
  | zero => simp [Same]
  | succ k ih =>
    intro j hj
    rw [Nat.mul_succ,← Nat.add_assoc,c.prior _ _ _ hj,ih _ hj]

theorem residue (m n : Nat) : c.dial (c.read m) n=m%2^n := by
  apply c.unique _ _ _ (Nat.mod_lt _ (Nat.pow_pos (by decide)))
  intro j hj
  have a := c.periodic (m%2^n) n (m/2^n) j hj
  rw [Nat.mod_add_div] at a
  exact a.symm

theorem congruent {u v : Bits} {n : Nat} (h : Same n u v) :
    c.dial u n=c.dial v n :=
  c.unique _ _ _ (c.small v n) (fun j hj => (c.sees v n j hj).trans (h j hj).symm)

theorem all_words (u : Bits) (n s : Nat) :
    ∃ m<2^n, Same n (c.read (s+m)) u ∧
      ∀ l<2^n, Same n (c.read (s+l)) u → m=l := by
  let shifted : Cycle := {
    read := fun k => c.read (s+k)
    turn := by intro k i;rw [← Nat.add_assoc,c.turn]
    prior := by intro k i;rw [← Nat.add_assoc];exact c.prior _ _
  }
  exact ⟨_,shifted.small u n,shifted.sees u n,fun l hl h => shifted.unique _ _ _ hl h⟩

end Cycle

namespace Tower
variable (c : Tower)

def digits (r : Row) : Bits := fun i => r (c.loc i)

def sequence : Cycle where
  read := fun m => c.digits (c.state m)
  turn := fun m i => (c.lift m i).different
  prior := fun m _ _ hj => (c.lift m _).above _ (c.order hj)

def observe (lags : Nat → Nat) : Cycle where
  read := fun m i => right (c.state m) (lags i) (c.loc i)
  turn := fun m i => ((c.lift m i).future _).different
  prior := fun m _ j hj => ((c.lift m _).future (lags j)).above _ (c.order hj)

theorem programmable (lags : Nat → Nat) (u : Bits) (n s : Nat) :
    ∃ m<2^n,
      (∀ i<n, right (c.state (s+m)) (lags i) (c.loc i)=u i) ∧
      ∀ l<2^n, (∀ i<n, right (c.state (s+l)) (lags i) (c.loc i)=u i) → m=l :=
  (c.observe lags).all_words u n s

end Tower
end Rule30.Dyadic
