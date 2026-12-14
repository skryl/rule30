import Rule30.RingClock

/-!
The next doubling must occur before more than 2^p different
p-bit words have been read. Otherwise two old periodic tails would
coincide. Every positive size 3 times a power of two is reached.
-/
namespace Rule30.RingScan

variable {x y : Tape} {b p m n : Nat}

theorem Repeats.same (h : Repeats x b p) (g : Repeats y b p) (hp : 0<p)
    (v : ∀ i<p,x (b+i)=y (b+i)) : Equal x y := by
  refine ⟨b,?_⟩
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hk
    by_cases lt : k<b+p
    · simpa only [show b+(k-b)=k by omega] using v (k-b) (by omega)
    rw [← show k-p+p=k by omega,h _ (by omega),g _ (by omega)]
    exact ih _ (by omega) (by omega)

private def pack (x : Tape) (b : Nat) : Nat → Nat
  | 0 => 0
  | p+1 => 2*pack x b p+(x (b+p)).toNat

private theorem small (x : Tape) (b p : Nat) : pack x b p<2^p := by
  induction p with
  | zero => simp [pack]
  | succ p ih =>
    rw [pack,Nat.pow_succ]
    have h : (x (b+p)).toNat≤1 := by cases x (b+p) <;> decide
    omega

private theorem unpack (e : pack x b p=pack y b p) :
    ∀ i<p,x (b+i)=y (b+i) := by
  induction p with
  | zero => intro i hi;omega
  | succ p ih =>
    rw [pack,pack] at e
    have a : pack x b p=pack y b p ∧ x (b+p)=y (b+p) := by
      cases hx : x (b+p) <;> cases hy : y (b+p) <;>
        rw [hx,hy] at e <;> simp [Bool.toNat] at e <;> first | omega | exact ⟨by omega,rfl⟩
    intro i hi
    by_cases h : i=p
    · subst i;exact a.2
    exact ih a.1 _ (by omega)

variable (s : Source)

theorem edge_order (e : m≤n) : s.edge m≤s.edge n :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) e)

theorem growth (n : Nat) :
    ∃ k, n≤k ∧ k<n+2^s.size n ∧ s.size k=s.size n ∧ s.Doubles k := by
  by_cases r : ∃ k, n≤k ∧ k<n+2^s.size n ∧ s.size k=s.size n ∧ s.Doubles k
  · exact r
  exfalso
  let p := s.size n
  let b := s.edge (n+2^p)
  have all (i : Nat) (e : i≤2^p) : s.size (n+i)=p := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have q := ih (by omega)
      rcases change s (n+i) with a|a
      · exact a.trans q
      exact False.elim (r ⟨n+i,by omega,by unfold p at *;omega,q,a⟩)
  have keep (i : Nat) (e : i≤2^p) : Repeats (s.tape (n+i)) b p := by
    have z := (ring s (n+i)).stable
    rw [all _ e] at z
    exact z.later (edge_order s (by omega))
  obtain ⟨i,j,lt,le,eq⟩ := Cascade.duplicate (2^p)
    (fun i => pack (s.tape (n+i)) b p) (fun _ => small _ _ _)
  have a := (keep i (by omega)).same (keep j le) (ring s n).least.1 (unpack eq)
  exact distinct s (2+(n+i)) (2+(n+j)) (by omega) a

noncomputable def Source.next (n : Nat) := Classical.choose (growth s n)

theorem reached (n : Nat) :
    n≤s.next n ∧ s.next n<n+2^s.size n ∧ s.size (s.next n)=s.size n ∧ s.Doubles (s.next n) :=
  Classical.choose_spec (growth s n)

noncomputable def Source.stage : Nat → Nat
  | 0 => s.next 0
  | k+1 => s.next (stage k+1)

theorem later (k : Nat) : s.stage k<s.stage (k+1) := (reached s (s.stage k+1)).1

theorem rank (k : Nat) : s.size (s.stage k)=3*2^k ∧ s.Doubles (s.stage k) := by
  induction k with
  | zero =>
    have a := (reached s 0).2.2
    simpa [Source.stage,Source.size] using a
  | succ k ih =>
    have a := (reached s (s.stage k+1)).2.2
    rw [Source.stage,a.1,ih.2,ih.1,Nat.pow_succ]
    exact ⟨by omega,a.2⟩

theorem unbounded (n : Nat) : ∃ k, n<s.size k ∧ s.Doubles k := by
  have h := Nat.lt_two_pow_self (n:=n)
  obtain ⟨q,d⟩ := rank s n
  exact ⟨_,by omega,d⟩

end Rule30.RingScan
