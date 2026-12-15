import Rule30.PrizeNested
import Rule30.PrizeSurvivors

/-!
Exact search for the five-residue condition in PrizeNested.

The two new bits of a hexadecimal digit along the orbit can be chosen
independently by setting two higher input bits, in order. In the finite
search this avoids enumerating any rejected input prefix. The diagonal
recurrence allows the same search by a cumulative XOR on bit vectors.
-/

namespace Rule30.Center.Digits
open Boundary Nested Survivors

variable {u v t n m d : Nat}

/-- Bit j on diagonal n, defined on 0 ≤ j ≤ n. -/
def diagonal (u n j : Nat) := (orbit u (n-j)).testBit j

theorem diagonal_top (u n : Nat) : diagonal u n n = u.testBit n := by
  simp [diagonal,orbit]

/-- The high-to-low cumulative XOR recurrence. Off the low boundary
the input to the XOR is the OR of two previous diagonals. -/
theorem diagonal_step (u n j : Nat) (le : j ≤ n) :
    diagonal u (n+1) j = (diagonal u (n+1) (j+1) ^^
      (diagonal u n j || (decide (0 < j) && diagonal u (n-1) (j-1)))) := by
  simp only [diagonal,show n+1-j=n-j+1 by omega,show n+1-(j+1)=n-j by omega,
    orbit,Boundary.next,Nat.testBit_xor,Nat.testBit_shiftRight,Nat.testBit_or,
    Nat.testBit_shiftLeft,Nat.add_comm 1 j]
  cases j with
  | zero => simp
  | succ j =>
    rw [show n-1-(j+1-1)=n-(j+1) by omega]
    simp

private theorem same :
    u % 2^n = v % 2^n ↔ ∀ j < n, u.testBit j = v.testBit j := by
  constructor
  · intro eq j lt
    have e := congrArg (fun x : Nat => x.testBit j) eq
    simpa only [Nat.testBit_mod_two_pow,decide_eq_true lt,Bool.true_and] using e
  · intro bits
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow]
    by_cases lt : j < n
    · rw [bits j lt]
    · simp [lt]

private theorem lower (eq : u % 2^n = v % 2^n) (le : m ≤ n) :
    u % 2^m = v % 2^m := same.mpr fun j lt => same.mp eq j (by omega)

private theorem extra :
    u % 2^(n+1) = v % 2^(n+1) ↔
    u % 2^n = v % 2^n ∧ u.testBit n = v.testBit n := by
  constructor
  · intro eq
    exact ⟨lower eq (by omega),same.mp eq n (by omega)⟩
  · rintro ⟨eq,bit⟩
    apply same.mpr
    intro j lt
    by_cases e : j = n
    · rwa [e]
    exact same.mp eq j (by omega)

/-- Fixing the first t input bits, equality of the next n input bits
is equivalent to equality of the first n bits at tick t. -/
theorem orbit_mod_iff (pre : u % 2^t = v % 2^t) (n : Nat) :
    orbit u t % 2^n = orbit v t % 2^n ↔ u % 2^(t+n) = v % 2^(t+n) := by
  induction n with
  | zero => simp [pre,Nat.mod_one]
  | succ n ih =>
    rw [extra,← Nat.add_assoc,extra,ih]
    by_cases eq : u % 2^(t+n) = v % 2^(t+n)
    · rw [wedge (same.mp eq) t n (by omega)]
    · simp [eq]

private theorem low_bits (eq : u % 2^(t+n) = v % 2^(t+n)) :
    orbit u t % 2^n = orbit v t % 2^n :=
  (orbit_mod_iff (lower eq (by omega : t ≤ t+n)) n).mpr eq

private theorem flip (u n : Nat) :
    (u+2^n).testBit n ≠ u.testBit n := by
  intro eq
  rw [Nat.testBit_to_div_mod,Nat.testBit_to_div_mod,
    Nat.add_div_right _ (Nat.two_pow_pos _),decide_eq_decide] at eq
  omega

/-- Setting bit n of a low prefix complements the entire diagonal. -/
theorem diagonal_flip (u n j : Nat) (le : j ≤ n) :
    diagonal (u+2^n) n j = !diagonal u n j := by
  have ne : diagonal (u+2^n) n j ≠ diagonal u n j := by
    intro eq
    have v := (wedge (same.mp (Nat.add_mod_right u (2^n))) (n-j) j (by omega)).mp eq
    rw [Nat.sub_add_cancel le] at v
    exact flip u n v
  cases a : diagonal (u+2^n) n j <;> cases b : diagonal u n j <;> simp_all

/-- Select the new input bit to match one bit of the target digit. -/
def fit (u t j d : Nat) :=
  if (orbit u t).testBit j = d.testBit j then u else u + 2^(t+j)

private theorem fit_prefix (u t j d : Nat) :
    fit u t j d % 2^(t+j) = u % 2^(t+j) := by
  unfold fit
  split
  · rfl
  · exact Nat.add_mod_right _ _

private theorem fit_bound {j : Nat} (small : u < 2^(t+j)) :
    fit u t j d < 2^(t+(j+1)) := by
  rw [← Nat.add_assoc,Nat.pow_succ]
  unfold fit
  split <;> omega

private theorem fit_match {j : Nat} (old : orbit u t % 2^j = d % 2^j) :
    orbit (fit u t j d) t % 2^(j+1) = d % 2^(j+1) := by
  refine extra.mpr ⟨(low_bits (fit_prefix _ _ _ _)).trans old,?_⟩
  unfold fit
  split
  · assumption
  · rename_i ne
    have diff : (orbit (u+2^(t+j)) t).testBit j ≠ (orbit u t).testBit j := by
      intro eq
      exact flip _ _ ((wedge (same.mp (Nat.add_mod_right u (2^(t+j)))) t j (by omega)).mp eq)
    cases a : (orbit (u+2^(t+j)) t).testBit j <;>
      cases b : (orbit u t).testBit j <;> cases c : d.testBit j <;> simp_all

/-- Match high bits 2 and 3. The low bits are already fixed. -/
def child (u t d : Nat) := fit (fit u t 2 d) t 3 d

private theorem child_bound (small : u < 2^(t+2)) :
    child u t d < 2^(t+4) := fit_bound (j:=3) (fit_bound (j:=2) small)

private theorem child_low (small : u < 2^(t+2)) :
    child u t d % 2^(t+2) = u := by
  rw [child,lower (fit_prefix (fit u t 2 d) t 3 d) (by omega : t+2 ≤ t+3),
    fit_prefix,Nat.mod_eq_of_lt small]

/-- Exact branch criterion. Each possible digit selects one and
only one extension, modulo the enlarged prefix length. -/
theorem child_iff (small : u < 2^(t+2)) (bound : d < 16)
    (bits : d % 4 = orbit u t % 4) :
    v % 2^(t+4) = child u t d ↔
      v % 2^(t+2) = u ∧ orbit v t % 16 = d := by
  have matchD : orbit (child u t d) t % 16 = d := by
    have m := fit_match (d:=d) (j:=3) (fit_match (d:=d) (j:=2) (u:=u) (t:=t) bits.symm)
    exact m.trans (Nat.mod_eq_of_lt bound)
  have child_lt : child u t d < 2^(t+4) := child_bound small
  have lo : child u t d % 2^(t+2) = u := child_low small
  constructor
  · intro eq
    have eq' := eq.trans (Nat.mod_eq_of_lt child_lt).symm
    exact ⟨(lower eq' (by omega)).trans lo,(low_bits (n:=4) eq').trans matchD⟩
  · rintro ⟨a,b⟩
    have pre := lower (a.trans lo.symm) (by omega : t ≤ t+2)
    exact ((orbit_mod_iff pre 4).mp (b.trans matchD.symm)).trans (Nat.mod_eq_of_lt child_lt)

/-- Candidate hexadecimal digits according to their two low bits. -/
def targets (low : Nat) : List Nat :=
  if low = 0 then [4,8] else if low = 1 then [1,5] else if low = 2 then [2] else []

private theorem target (a : Nat) :
    d ∈ targets a ↔ d < 16 ∧ Digit d ∧ d % 4 = a := by
  unfold targets Digit
  split
  · simp
    omega
  split
  · simp
    omega
  split <;> simp <;> omega

/-- Starting with t+2 known bits, append m pairs of bits, retaining
exactly the admissible digits at ticks t, t+2, ..., t+2m-2. -/
def words : Nat → Nat → Nat → List Nat
  | 0, u, _ => [u]
  | m+1, u, t =>
    (targets (orbit u t % 4)).flatMap fun d => words m (child u t d) (t+2)

theorem mem_words (small : u < 2^(t+2)) :
    v ∈ words m u t ↔ v % 2^(t+2) = u ∧ v < 2^(t+2+2*m) ∧
      ∀ j < m, Digit (orbit v (t+2*j)) := by
  induction m generalizing u t with
  | zero =>
    simp only [words,List.mem_singleton,Nat.mul_zero,Nat.add_zero]
    constructor
    · rintro rfl
      exact ⟨Nat.mod_eq_of_lt small,small,fun j lt => by omega⟩
    · rintro ⟨eq,lt,_⟩
      rwa [Nat.mod_eq_of_lt lt] at eq
  | succ m ih =>
    rw [words,List.mem_flatMap,show t+2+2*(m+1)=t+2+2+2*m by omega]
    constructor
    · rintro ⟨d,allowed,rest⟩
      obtain ⟨bound,good,bits⟩ := (target _).mp allowed
      obtain ⟨pre,lt,tail⟩ := (ih (child_bound small)).mp rest
      obtain ⟨eq,current⟩ := (child_iff small bound bits).mp pre
      refine ⟨eq,lt,fun j hj => ?_⟩
      cases j with
      | zero =>
        change Digit (orbit v t)
        simpa only [Digit,current,Nat.mod_eq_of_lt bound] using good
      | succ j =>
        rw [show t+2*(j+1)=t+2+2*j by omega]
        exact tail j (by omega)
    · rintro ⟨pre,lt,all⟩
      have first : Digit (orbit v t) := all 0 (by omega)
      have good : Digit (orbit v t % 16) := by simpa [Digit] using first
      have eq : orbit v t % 4 = orbit u t % 4 :=
        low_bits (n:=2) (pre.trans (Nat.mod_eq_of_lt small).symm)
      have bits : orbit v t % 16 % 4 = orbit u t % 4 := by omega
      have bound : orbit v t % 16 < 16 := by omega
      refine ⟨orbit v t % 16,(target _).mpr ⟨bound,good,bits⟩,?_⟩
      apply (ih (child_bound small)).mpr
      refine ⟨(child_iff small bound bits).mpr ⟨pre,rfl⟩,lt,fun j hj => ?_⟩
      rw [show t+2+2*j=t+2*(j+1) by omega]
      exact all _ (by omega)

private theorem unique_flat {l : List Nat} {f : Nat → List Nat} (ok : l.Nodup)
    (each : ∀ a ∈ l, (f a).Nodup)
    (disjoint : ∀ a ∈ l, ∀ b ∈ l, ∀ x ∈ f a, x ∈ f b → a = b) :
    (l.flatMap f).Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.nodup_cons] at ok
    rw [List.flatMap_cons,List.Nodup,List.pairwise_append]
    have later (b : Nat) (inL : b ∈ l) : b ∈ a::l := List.mem_cons_of_mem _ inL
    have here : a ∈ a::l := by simp
    refine ⟨each a here,ih ok.2 (fun b hb => each _ (later b hb))
      (fun b hb c hc => disjoint _ (later b hb) _ (later c hc)),?_⟩
    rintro x hx y hy rfl
    obtain ⟨b,hb,hx'⟩ := List.mem_flatMap.mp hy
    exact ok.1 ((disjoint _ here _ (later b hb) x hx hx').symm ▸ hb)

theorem unique_words (small : u < 2^(t+2)) (m : Nat) : (words m u t).Nodup := by
  induction m generalizing u t with
  | zero => simp [words]
  | succ m ih =>
    rw [words]
    apply unique_flat
    · unfold targets
      split
      · decide
      split
      · decide
      split <;> decide
    · exact fun _ _ => ih (child_bound small)
    · intro a ha b hb x xa xb
      have first {d : Nat} (hd : d ∈ targets (orbit u t % 4))
          (hx : x ∈ words m (child u t d) (t+2)) : orbit x t % 16 = d := by
        obtain ⟨bound,_,bits⟩ := (target _).mp hd
        have pre := ((mem_words (child_bound small)).mp hx).1
        exact ((child_iff small bound bits).mp pre).2
      exact (first ha xa).symm.trans (first hb xb)

private theorem next_low (small : u < 2^(t+2)) (h : d ∈ targets (orbit u t % 4)) :
    orbit (child u t d) (t+2) % 4 = orbit d 2 % 4 := by
  obtain ⟨bound,_,bits⟩ := (target _).mp h
  have pre : child u t d % 2^(t+4) = child u t d := Nat.mod_eq_of_lt (child_bound small)
  have cur := ((child_iff small bound bits).mp pre).2
  exact low_bits (t:=2) (n:=2) (cur.trans (Nat.mod_eq_of_lt bound).symm)

private def weight (m a : Nat) := if a=2 then fib (m+1) else fib (m+2)

private theorem length_words (small : u < 2^(t+2)) (ok : orbit u t % 4 ≠ 3) (m : Nat) :
    (words m u t).length = weight m (orbit u t % 4) := by
  induction m generalizing u t with
  | zero =>
    unfold weight
    split <;> rfl
  | succ m ih =>
    have each (d e : Nat) (h : d ∈ targets (orbit u t % 4))
        (eq : orbit d 2 % 4 = e) (ne : e ≠ 3) :
        (words m (child u t d) (t+2)).length = weight m e := by
      have q := (next_low small h).trans eq
      rw [ih (child_bound small) (by rwa [q]),q]
    rw [words]
    rcases (show orbit u t % 4=0 ∨ orbit u t % 4=1 ∨ orbit u t % 4=2 by omega) with h|h|h
    · rw [h,show targets 0=[4,8] by rfl]
      simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,List.length_append]
      rw [each 4 1 (by rw [h];decide) (by decide) (by decide),
        each 8 2 (by rw [h];decide) (by decide) (by decide)]
      exact (fib.eq_3 (m+1)).symm
    · rw [h,show targets 1=[1,5] by rfl]
      simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,List.length_append]
      rw [each 1 2 (by rw [h];decide) (by decide) (by decide),
        each 5 1 (by rw [h];decide) (by decide) (by decide),Nat.add_comm]
      exact (fib.eq_3 (m+1)).symm
    · rw [h,show targets 2=[2] by rfl]
      simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
      rw [each 2 0 (by rw [h];decide) (by decide) (by decide)]
      rfl

/-- Candidates in the progression 596 modulo 4096, up to width 12+2m. -/
def candidates (m : Nat) := words m 596 10

/-- The five first tested digits are forced by the residue 596. -/
private theorem initial (pre : v % 4096 = 596) {j : Nat} (lt : j < 5) :
    Digit (orbit v (2*j)) := by
  have known : ∀ k : Fin 5, Digit (orbit 596 (2*k.val)) := by
    unfold Digit
    decide +kernel
  have eq : v % 2^12 = 596 % 2^12 := pre
  have current : orbit v (2*j) % 16 = orbit 596 (2*j) % 16 :=
    low_bits (t:=2*j) (n:=4) (lower eq (by omega))
  unfold Digit
  rw [current]
  exact known ⟨j,lt⟩

/-- Exact coverage. Every other input of this width has escaped by
tick 2*(m+4). The C++ search continues these survivors from the next
even tick, with every higher input bit set to zero. -/
theorem mem_candidates :
    v ∈ candidates m ↔ v % 4096 = 596 ∧ v < 2^(12+2*m) ∧
      ∀ k < m+5, Digit (orbit v (2*k)) := by
  rw [candidates,mem_words (by decide)]
  constructor
  · rintro ⟨pre,lt,tail⟩
    refine ⟨pre,lt,fun k hk => ?_⟩
    by_cases early : k < 5
    · exact initial pre early
    rw [show 2*k=10+2*(k-5) by omega]
    exact tail _ (by omega)
  · rintro ⟨pre,lt,all⟩
    refine ⟨pre,lt,fun j hj => ?_⟩
    rw [show 10+2*j=2*(j+5) by omega]
    exact all _ (by omega)

theorem candidates_nodup (m : Nat) : (candidates m).Nodup :=
  unique_words (by decide) m

/-- Exactly Fib(m+2) distinct survivors among the 4^m possibilities. -/
theorem candidates_length (m : Nat) : (candidates m).length = fib (m+2) := by
  rw [candidates,length_words (by decide) (by decide)]
  rfl

/-- Finite postprocessing only needs to examine the candidate list.
Escapes at indices 0 through m+4 have already been accounted for. -/
theorem finite_escape {K : Nat} (late : m+4 ≤ K)
    (found : ∀ u ∈ candidates m, ∃ k ≤ K, ¬Digit (orbit u (2*k)))
    (pre : v % 4096 = 596) (lt : v < 2^(12+2*m)) :
    ∃ k ≤ K, ¬Digit (orbit v (2*k)) := by
  by_cases h : ∀ k < m+5, Digit (orbit v (2*k))
  · exact found _ (mem_candidates.mpr ⟨pre,lt,h⟩)
  exact Classical.byContradiction fun none => h fun k hk =>
    Classical.byContradiction fun bad => none ⟨k,by omega,bad⟩

/-- An infinite counterexample is exactly a fixed natural number
appearing at arbitrarily large levels of the search. Equivalently,
its path eventually appends only pairs of zero bits. -/
theorem fixed_iff (u : Nat) :
    (u % 4096 = 596 ∧ ∀ k, Digit (orbit u (2*k))) ↔
      ∀ N, ∃ m ≥ N, u ∈ candidates m := by
  constructor
  · rintro ⟨pre,all⟩ N
    refine ⟨N+u,by omega,mem_candidates.mpr ⟨pre,?_,fun k _ => all k⟩⟩
    exact Nat.lt_of_lt_of_le Nat.lt_two_pow_self
      (Nat.pow_le_pow_right (by decide) (by omega))
  · intro many
    obtain ⟨m,_,start⟩ := many 0
    refine ⟨(mem_candidates.mp start).1,fun k => ?_⟩
    obtain ⟨j,late,h⟩ := many k
    exact (mem_candidates.mp h).2.2 k (by omega)

/-- Every finite horizon has a natural-number survivor. An all-time
argument for escape must therefore depend on the input. -/
theorem arbitrarily_long (K : Nat) :
    ∃ u, u % 4096 = 596 ∧ ∀ k ≤ K, Digit (orbit u (2*k)) := by
  have pos (n : Nat) : 0 < fib (n+1) := by
    induction n with
    | zero => decide
    | succ n ih =>
      rw [fib]
      omega
  have len : 0 < (candidates K).length := by rw [candidates_length]; exact pos (K+1)
  cases eq : candidates K with
  | nil => simp [eq] at len
  | cons u l =>
    have h : u ∈ candidates K := by simp [eq]
    obtain ⟨pre,_,all⟩ := mem_candidates.mp h
    exact ⟨u,pre,fun k hk => all k (by omega)⟩

end Rule30.Center.Digits
