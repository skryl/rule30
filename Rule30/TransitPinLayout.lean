import Rule30.TransitTapMax

/-!
Independent raw data may occupy a subset of the strip. The same three
states that test possible period doublings test which placements admit
all triangular tables at a common clock. Here a marked site is a data
bit and an unmarked site may be arbitrary padding.
-/
namespace Rule30.Controlled.Exact.Lift.Pins
open Arithmetic

variable {b : Tape} {n m : Nat} {f : Test}

/-- Reads only the marked inputs with indices strictly below n. -/
def Reads (b : Tape) (n : Nat) (f : Test) : Prop :=
  ∀ x y, (∀ i, i<n → b i=true → x i=y i) → f x=f y

def Commands (m : Nat) (b : Tape) (a : Nat → Test) :=
  ∀ j, j<m → b j=true → Reads b j (a j)

def table (m : Nat) (b : Tape) (a : Nat → Test) : Transform :=
  fun x j => x j ^^ (if j<m ∧ b j=true then a j x else false)

theorem Reads.small (h : Reads b n f) : Small n f := fun x y e => h x y (fun i lt _ => e i lt)

theorem Reads.shorten (h : Reads b (n+1) f) (z : b n=false) : Reads b n f := by
  intro x y e
  apply h
  intro i lt hi
  by_cases a : i=n
  · rw [a,z] at hi;contradiction
  exact e _ (by omega) hi

theorem Reads.drop (h : Reads b (n+1) f) : Reads b n (delta n f) := by
  intro x y e
  rw [delta,delta]
  by_cases c : x n=y n
  · have a : f x=f y := h _ _ (fun i lt hi => by
      by_cases p : i=n
      · rwa [p]
      exact e i (by omega) hi)
    have l : f (Transit.Integrals.flip x n) = f (Transit.Integrals.flip y n) := by
      apply h
      intro i lt hi
      by_cases p : i=n
      · simp [Transit.Integrals.flip,p,c]
      simp [Transit.Integrals.flip,p,e i (by omega) hi]
    rw [a,l]
  have a : x n = !y n :=
    (show ∀ a b : Bool, a≠b → a= !b by decide) _ _ c
  have q : f x=f (Transit.Integrals.flip y n) := by
    apply h
    intro i lt hi
    by_cases p : i=n
    · simp [Transit.Integrals.flip,p,a]
    simp [Transit.Integrals.flip,p,e i (by omega) hi]
  have r : f (Transit.Integrals.flip x n)=f y := by
    apply h
    intro i lt hi
    by_cases p : i=n
    · simp [Transit.Integrals.flip,p,a]
    simp [Transit.Integrals.flip,p,e i (by omega) hi]
  rw [q,r,Bool.xor_comm]

theorem Reads.legal (h : Reads b n f) (a : openBit b n=true) : Admissible n f := by
  induction n using Nat.strongRecOn generalizing f with
  | ind n ih =>
    match n with
    | 0 => exact h.small
    | 1 => exact h.small
    | n+2 =>
      rw [openBit] at a
      cases q : b (n+1) with
      | false => exact no_last (h.shorten q).small
      | true =>
        rw [q,if_pos rfl] at a
        cases p : b n with
        | true => simp [p] at a
        | false =>
          rw [p,if_neg (by decide)] at a
          exact ⟨h.small,ih n (by omega) (h.drop.shorten p) a⟩

theorem table_tri {a : Nat → Test} (h : Commands m b a) :
    Unitriangular (table m b a) := by
  intro x y i e
  by_cases v : i<m ∧ b i=true
  · simp only [table,if_pos v,(h i v.1 v.2).small x y e]
    exact (show ∀ u v r : Bool, ((u ^^ r) ^^ (v ^^ r)) = (u ^^ v) by decide) _ _ _
  simp [table,v]

theorem table_flat {a : Nat → Test} (p : Fits m b) (h : Commands m b a) :
    Flat m (table m b a) := by
  intro i lt
  cases v : b i with
  | false =>
    rw [show toggle (table m b a) i = fun _ => false by funext x;simp [toggle,table,v]]
    exact zero i
  | true =>
    rw [show toggle (table m b a) i = a i by
      funext x
      simp only [toggle,table,if_pos (And.intro lt v)]
      exact (show ∀ x y : Bool, ((x ^^ y) ^^ x) = y by decide) _ _]
    apply (h i lt v).legal
    cases q : openBit b i with
    | false => rw [p _ lt q] at v;contradiction
    | true => rfl

end Rule30.Controlled.Exact.Lift.Pins
