import Rule30.PrizeBoundary

/-!
How many possible left rays survive the integer tests for Problem 1?

Adding 2^n flips the parity at tick n without changing earlier samples.
This gives an exact Fibonacci count for the search for multiples of four
on every interval of 2^n consecutive integers. A separate finite-state
bound uses the right exterior under a proposed alternating center trace.
Neither count excludes a particular exceptional orbit.
-/

namespace Rule30.Center.Survivors
open Boundary

/-- Parity of the autonomous left integer at tick t. -/
def head (z t : Nat) := (orbit z t).testBit 0

/-- Agreement below input index n makes the equality of any diagonal-n
bit equivalent to the equality of the input bit at n. -/
theorem wedge {x y n : Nat}
    (same : ∀ j < n, x.testBit j = y.testBit j)
    (t j : Nat) (le : t+j ≤ n) :
    (orbit x t).testBit j = (orbit y t).testBit j ↔
    x.testBit (t+j) = y.testBit (t+j) := by
  induction t generalizing j with
  | zero => simp [orbit]
  | succ t ih =>
    have here := (ih j (by omega)).mpr (same _ (by omega))
    have below := (ih (j-1) (by omega)).mpr (same _ (by omega))
    rw [orbit,orbit,Boundary.next,Boundary.next,Nat.testBit_xor,Nat.testBit_xor,
      Nat.testBit_shiftRight,Nat.testBit_shiftRight,Nat.testBit_or,Nat.testBit_or,
      Nat.testBit_shiftLeft,Nat.testBit_shiftLeft,here,below,Bool.xor_left_inj,
      show t+1+j=t+(1+j) by omega]
    exact ih _ (by omega)

/-- The output at t is permutative in input bit t, for every lower prefix. -/
theorem triangular (z n : Nat) :
    (∀ t < n, head (z+2^n) t = head z t) ∧
    head (z+2^n) n = !head z n := by
  have same (j : Nat) (lt : j < n) : (z+2^n).testBit j = z.testBit j := by
    have e := congrArg (fun k : Nat => k.testBit j) (Nat.add_mod_right z (2^n))
    simpa only [Nat.testBit_mod_two_pow,decide_eq_true lt,Bool.true_and] using e
  constructor
  · exact fun t lt => (wedge same t 0 (by omega)).mpr (same _ (by omega))
  have ne : head (z+2^n) n ≠ head z n := by
    intro eq
    have bad := (wedge same n 0 (by omega)).mp eq
    rw [Nat.add_zero,Nat.testBit_to_div_mod,Nat.testBit_to_div_mod,
       Nat.add_div_right _ (Nat.two_pow_pos _),decide_eq_decide] at bad
    omega
  cases a : head (z+2^n) n <;> cases b : head z n <;> simp_all

/-- The length n parity word has no two consecutive zeros. -/
def survives : Nat → Nat → Bool
  | 0, _ => true
  | 1, _ => true
  | n+2, z => survives (n+1) z && (head z n || head z (n+1))

/-- A hit at tick t needs the two parity samples at t and t+1. -/
theorem survives_iff (n z : Nat) :
    survives n z = true ↔ ∀ t : Nat, t+1 < n → orbit z t % 4 ≠ 0 := by
  induction n with
  | zero => simp [survives]
  | succ n ih =>
    cases n with
    | zero => simp [survives]
    | succ n =>
      have pair : (head z n || head z (n+1)) = true ↔ orbit z n % 4 ≠ 0 := by
        rw [Ne,Boundary.double_even,head,head,orbit]
        cases (orbit z n).testBit 0 <;> cases (Boundary.next (orbit z n)).testBit 0 <;> decide
      rw [survives,Bool.and_eq_true,ih,pair]
      constructor
      · rintro ⟨early,last⟩ t lt
        by_cases eq : t = n
        · exact eq.symm ▸ last
        exact early t (by omega)
      · intro all
        exact ⟨fun t lt => all t (by omega),all _ (by omega)⟩

private theorem lower {x y n : Nat} (same : ∀ t < n, head x t = head y t) :
    survives n x = survives n y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero => rfl
    | succ n =>
      rw [survives,survives,ih (fun t lt => same t (by omega)),same _ (by omega),
        same _ (by omega)]

/-- Count a test on [s, s + 2^n). No alignment of the interval is needed. -/
def count (s n : Nat) (p : Nat → Bool) :=
  (List.range (2^n)).countP (fun j => p (s+j))

private theorem sum_count {p q r u : Nat → Bool} (l : List Nat)
    (rule : ∀ j, (p j).toNat+(q j).toNat = (r j).toNat+(u j).toNat) :
    l.countP p + l.countP q = l.countP r + l.countP u := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have add (b : Bool) : (if b then 1 else 0) = b.toNat := by cases b <;> rfl
    simp only [List.countP_cons,add]
    have h := rule a
    omega

private theorem split_count {n : Nat} {p q r : Nat → Bool} (s : Nat)
    (rule : ∀ z, (p z).toNat+(p (z+2^n)).toNat = (q z).toNat+(r z).toNat) :
    count s (n+1) p = count s n q + count s n r := by
  unfold count
  rw [Nat.pow_succ,Nat.mul_two,List.range_add,List.countP_append,List.countP_map]
  apply sum_count
  intro j
  simp only [Function.comp_apply,show s+(2^n+j)=s+j+2^n by omega]
  exact rule _

private def endsHigh (n z : Nat) := survives n z && head z n

private theorem last_high (s n : Nat) : count s (n+1) (endsHigh n) = count s n (survives n) := by
  have split : count s (n+1) (endsHigh n) =
      count s n (survives n) + count s n (fun _ => false) := by
    apply split_count
    intro z
    obtain ⟨same,flip⟩ := triangular z n
    rw [endsHigh,endsHigh,lower same,flip]
    cases survives n z <;> cases head z n <;> rfl
  simpa [count] using split

theorem recurrence (s n : Nat) :
    count s (n+2) (survives (n+2)) =
      count s (n+1) (survives (n+1)) + count s n (survives n) := by
  rw [← last_high s n]
  apply split_count
  intro z
  obtain ⟨same,flip⟩ := triangular z (n+1)
  rw [survives,survives,lower same,same n (by omega),flip,endsHigh]
  cases n with
  | zero => cases head z 0 <;> cases head z 1 <;> rfl
  | succ n =>
    rw [survives]
    cases survives (n+1) z <;> cases head z n <;> cases head z (n+1) <;>
      cases head z (n+1+1) <;> rfl

def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n+2 => fib (n+1) + fib n

/-- Exactly F(n+2) integers in any interval of length 2^n avoid
multiples of four at all ticks t with t+1 < n, including tick zero. -/
theorem fibonacci_count (s n : Nat) : count s n (survives n) = fib (n+2) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => rfl
    | 1 => rfl
    | n+2 =>
      rw [recurrence,ih _ (by omega),ih n (by omega)]
      conv => rhs; rw [fib]

end Rule30.Center.Survivors

namespace Rule30.Center.Survivors
open Boundary Masks Cycle Reverse

/-!
Read a candidate response from right to left. A node records a set of
forbidden seven-cell right prefixes, its successors on a 0 and a 1, and
an integer weight. The mask of a successor can be any subset of the
one-step exclusions. This permits merging states by intersection.

The table was obtained by closing the empty mask under both observations,
merging equal continuation languages, then increasing weights from 1000
times the five-step path counts until 10(w₀+w₁) ≤ 13w everywhere.
Only the local inequalities and inclusions are used in the proof.
-/
private abbrev State := Fin 34

private structure Node where
  bad : Nat
  low : State
  high : State
  w : Nat

private def nodes : Vector Node 34 := #v[
  ⟨0x00000000000000000000000000000000,  1,  2, 24266⟩,
  ⟨0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,  3,  2, 21358⟩,
  ⟨0x55555555555555555555555555555555,  4,  5, 10187⟩,
  ⟨0xabababababababababababababababab,  6,  2, 17578⟩,
  ⟨0xfefefefefefefefefefefefefefefefe,  7,  8, 13243⟩,
  ⟨0xffffffffffffffffffffffffffffffff,  5,  5,     0⟩,
  ⟨0xafafafefafafafefafafafefafafafef,  9,  2, 12664⟩,
  ⟨0xfbfbfbbbfbfbfbbbfbfbfbbbfbfbfbbb, 10, 11, 11417⟩,
  ⟨0xddd5ddd5ddd5ddd5ddd5ddd5ddd5ddd5, 12,  5,  5798⟩,
  ⟨0xbfbfbfffbfbfbfffbfbfbfffbfbfbfff,  5, 13,  6275⟩,
  ⟨0xefefefefefefefefefefefefefefefef,  9,  8,  9287⟩,
  ⟨0x7f7f7fff7f7f7fff7f7f7fff7f7f7fff, 14,  5,  5555⟩,
  ⟨0xfffefffefffefffefffefffefffefffe, 15,  8,  7537⟩,
  ⟨0xf7fff77ff7fff77ff7fff77ff7fff77f, 16,  5,  8157⟩,
  ⟨0xfefffffffefffffffeffffffffffffff, 17,  5,  7221⟩,
  ⟨0xfffbfffbfffbfffffffbfffbfffbffff, 18, 19,  4000⟩,
  ⟨0xfffffefffffffefffffffefffefffeff, 20, 21, 10604⟩,
  ⟨0xfbfffffffbfffffbfbffffffffffffbf, 22, 11,  9387⟩,
  ⟨0xffefffffffefefefffefffffffefefef, 23, 21,  5152⟩,
  ⟨0x7dff7fff7ffffdff7dff7fff7ffffdff,  5,  5,     0⟩,
  ⟨0xfbfffbbffffffbbffbfffbbffbfffbbb, 24, 11, 11417⟩,
  ⟨0xdfddffd7ffd5dffddfd5ffd7ffd5dfd5, 25,  5,  2367⟩,
  ⟨0xffffefefffffffffffffefefefffffff,  9, 26,  6648⟩,
  ⟨0xbfffbfffffffffffbfffbfffbfffffff,  5, 27,  4330⟩,
  ⟨0xefffefefefffffffefffefefefffffff,  9, 28,  9287⟩,
  ⟨0xfffffffffffefffefffefffffffefffe, 15, 19,  3077⟩,
  ⟨0xfff7fffddfffffdfdff7fffdfffffff5, 29,  5,  2367⟩,
  ⟨0xf7fff7fff7ffff7ff7fff7fff7fff77f, 30,  5,  5629⟩,
  ⟨0xfff7dffddfffffd7dff7dffddffffff5, 31,  5,  5798⟩,
  ⟨0xfffffffffffffffffffffffffffffffe, 32, 19,  3077⟩,
  ⟨0xfffffffffffffefffffffffffffffeff, 33, 21,  7317⟩,
  ⟨0xfffefffffffffffffffefffffffffffe, 32,  8,  7537⟩,
  ⟨0xfffffffffffffffffffffffffffbffff, 18,  5,  4000⟩,
  ⟨0xffffffbffffffbffffffffbffffffbfb, 24, 19,  7144⟩]

private def node (s : State) : Node := nodes[s]

private def move (s : State) (b : Bool) : State :=
  if b then (node s).high else (node s).low

private def reject (s : State) (b : Bool) :=
  mask 7 false (!b) ||| pre 7 false (pre 7 true (node s).bad)

private def paths : Nat → State → Nat
  | 0, s => if s = 5 then 0 else 1
  | n+1, s => paths n (move s false) + paths n (move s true)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
private theorem certificate : ∀ s : State,
    (∀ b : Bool, (node (move s b)).bad &&& reject s b = (node (move s b)).bad) ∧
    1000 * paths 5 s ≤ (node s).w ∧
    10*((node (move s false)).w + (node (move s true)).w) ≤ 13*(node s).w := by
  decide +kernel

private theorem growth (m : Nat) (s : State) :
    1000 * 10^m * paths (m+5) s ≤ 13^m * (node s).w := by
  induction m generalizing s with
  | zero => simpa using (certificate s).2.1
  | succ m ih =>
    have L := ih (move s false)
    have H := ih (move s true)
    have step := Nat.mul_le_mul_left (13^m) (certificate s).2.2
    rw [Nat.mul_left_comm (13^m) 10,Nat.mul_add (13^m),
      Nat.mul_left_comm (13^m) 13] at step
    rw [show m+1+5=m+5+1 by omega,paths,Nat.pow_succ,Nat.pow_succ,
      ← Nat.mul_assoc 1000,Nat.mul_comm (1000*10^m) 10,Nat.mul_assoc 10,
      Nat.mul_add (1000*10^m),Nat.mul_comm (13^m) 13,Nat.mul_assoc 13]
    omega

private theorem path_count (n : Nat) : paths n 0 * 10^n ≤ 7 * 13^n := by
  by_cases small : n < 5
  · have first : ∀ k : Fin 5, paths k.val 0 * 10^k.val ≤ 7 * 13^k.val := by
      decide +kernel
    exact first ⟨n,small⟩
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt small)
  rw [Nat.add_comm 5 m]
  have bound := growth m 0
  rw [show (node 0).w=24266 by decide,Nat.mul_comm (13^m) 24266,
    Nat.mul_assoc,Nat.mul_comm (10^m)] at bound
  rw [Nat.pow_add,Nat.pow_add,← Nat.mul_assoc,← Nat.mul_assoc]
  omega

end Rule30.Center.Survivors

namespace Rule30.Center.Survivors
open Boundary Masks Cycle Reverse

/-- Two adjacent time words allow recovery of an initial spatial word.
The right input only matters at samples where the left one is zero. -/
theorem decode_spatial {x : Row} {i : Int} {n h r : Nat}
    (left : ∀ t < n, h.testBit t = run x t (i-1))
    (inputs : ∀ t < n, (h.testBit t || r.testBit t) =
      (run x t (i-1) || run x t i)) :
    decode n h r = leftWord x i n := by
  induction n generalizing h r i with
  | zero => rfl
  | succ n ih =>
    have a (t : Nat) (ht : t < n) :
        ((h >>> 1) ^^^ (h ||| r)).testBit t = run x t (i-1-1) := by
      rw [Nat.testBit_xor,Nat.testBit_shiftRight,Nat.add_comm 1 t,left _ (by omega),
        Nat.testBit_or,inputs _ (by omega),run,step,localRule,Int.sub_add_cancel,
        Bool.xor_assoc,Bool.xor_self,Bool.xor_false]
    have b := ih (i:=i-1) (r:=h) a (fun t ht => by rw [a t ht,left t (by omega)])
    have first : h % 2 = (x (i-1)).toNat := by
      have e := left 0 (by omega)
      rw [Nat.testBit_zero,run] at e
      cases bit : x (i-1) <;> rw [bit] at e <;> simp_all <;> omega
    rw [decode,first,b,leftWord,leftWord,word,Int.sub_zero]
    have shifted (x : Row) (j k : Int) (d : Nat) :
        word (fun t => x (j-t)) k d = word (fun t => x ((j-k)-t)) 0 d := by
      have aux (u : Int) :
          word (fun t => x (j-t)) (k+u) d = word (fun t => x ((j-k)-t)) u d := by
        induction d generalizing u with
        | zero => rfl
        | succ d rec =>
          rw [word,word,Int.add_assoc k u 1,rec,show j-(k+u)=j-k-u by omega]
      simpa using aux 0
    rw [shifted x (i-1) (0+1) n]
    simp

private def extend (k : Nat) (b : Bool) (v : Nat) :=
  (v % 2^(2*k)) ||| ((if b then 2 else 3) <<< (2*k))

private def labels : Nat → State → List Nat
  | 0, s => if s = 5 then [] else [0]
  | k+1, s =>
    (labels k (move s false)).map (extend k false) ++
    (labels k (move s true)).map (extend k true)

private theorem label_count (n : Nat) (s : State) : (labels n s).length = paths n s := by
  induction n generalizing s with
  | zero => rw [labels,paths];split <;> rfl
  | succ n ih => simp [labels,paths,ih]

variable {x : Row} {i : Int} {k n : Nat} {s : State}

private theorem push_back
    (phase : run x (2*k) i = false ∧ run x (2*k+1) i = true)
    (outside : ¬Member (run x (2*(k+1))) i 7 (node s).bad) :
    ¬Member (run x (2*k)) i 7 (node (move s (run x (2*k) (i+1)))).bad := by
  intro member
  let b := run x (2*k) (i+1)
  have bad : Member (run x (2*k)) i 7 (reject s b) := by
    change Member (run x (2*k)) i 7 (node (move s b)).bad at member
    rw [Member,← (certificate s).1 b,Nat.testBit_and,Bool.and_eq_true] at member
    exact member.2
  rw [Member,reject,Nat.testBit_or,Bool.or_eq_true] at bad
  rcases bad with miss | both
  · have e : b = !b := by
      apply mask_ok (by decide : 0 < 7) phase.1
      rw [phase.1]
      exact miss
    exact (Bool.not_eq_self _).mp e.symm
  · apply outside
    rw [show 2*(k+1)=2*k+1+1 by omega]
    have pass {t m : Nat} {c : Bool}
        (v : Member (run x t) i 7 (pre 7 c m)) (bit : run x t i = c) :
        Member (run x (t+1)) i 7 m := by
      rw [← bit] at v
      exact pre_step _ _ _ _ v
    exact pass (pass both phase.1) phase.2

private theorem trace_labels
    (trace : ∀ t ≤ 2*n, run x t i = decide (t%2 = 1))
    (outside : ¬Member (run x (2*n)) i 7 (node s).bad) :
    ∃ h ∈ labels n s, ∀ t < 2*n, h.testBit t = run x t (i-1) := by
  induction n generalizing s with
  | zero =>
    have ne : s ≠ 5 := by
      rintro rfl
      apply outside
      rw [show (node 5).bad=full 7 by decide, Member,full_bit,decide_eq_true (short _ _ _)]
    exact ⟨0,by simp [labels,ne],fun t lt => by omega⟩
  | succ n ih =>
    have phase : run x (2*n) i = false ∧ run x (2*n+1) i = true := by
      rw [trace _ (by omega),trace _ (by omega),decide_eq_false_iff_not,decide_eq_true_eq]
      omega
    let b := run x (2*n) (i+1)
    obtain ⟨h,mem,eq⟩ := ih (fun t lt => trace t (by omega)) (push_back phase outside)
    refine ⟨extend n b h,?_,fun t lt => ?_⟩
    · change h ∈ labels n (move s b) at mem
      rw [labels,List.mem_append]
      cases e : b <;> rw [e] at mem
      · exact .inl (List.mem_map.mpr ⟨h,mem,rfl⟩)
      · exact .inr (List.mem_map.mpr ⟨h,mem,rfl⟩)
    rw [extend,Nat.testBit_or,Nat.testBit_mod_two_pow,Nat.testBit_shiftLeft]
    by_cases early : t < 2*n
    · simp [early,show ¬t ≥ 2*n by omega,eq _ early]
    rw [decide_eq_false early,decide_eq_true (by omega : t ≥ 2*n),
      Bool.false_and,Bool.true_and,Bool.false_or]
    rcases (show t = 2*n ∨ t = 2*n+1 by omega) with rfl|rfl
    · have e := phase.2
      rw [run,step,localRule,phase.1,Bool.false_or] at e
      rw [Nat.sub_self]
      unfold b
      cases y : run x (2*n) (i+1) <;> rw [y] at e <;>
        cases l : run x (2*n) (i-1) <;> rw [l] at e <;> first | rfl | contradiction
    · have e : run x (2*n+1+1) i = false := by
        rw [trace _ (by omega),decide_eq_false_iff_not]
        omega
      rw [run,step,localRule,phase.2,Bool.true_or] at e
      have on : run x (2*n+1) (i-1) = true := by simpa using e
      rw [on,show 2*n+1-2*n=1 by omega]
      cases b <;> rfl

/-- A computable list of candidate 2n-bit initial left words. -/
def cover (n : Nat) := (labels n 0).map fun h => decode (2*n) h 0

theorem cover_size (n : Nat) : (cover n).length * 10^n ≤ 7 * 13^n := by
  rw [cover,List.length_map,label_count]
  exact path_count n

/-- Works even if both initial exteriors are infinite, and for a
finite alternating window beginning at any time by shifting the row. -/
theorem cover_complete (trace : ∀ t ≤ 2*n, run x t i = decide (t%2 = 1)) :
    leftWord x i (2*n) ∈ cover n := by
  have outside : ¬Member (run x (2*n)) i 7 (node 0).bad := by
    rw [Member,show (node 0).bad=0 by decide,Nat.zero_testBit]
    decide
  obtain ⟨h,mem,eq⟩ := trace_labels trace outside
  refine List.mem_map.mpr ⟨h, mem,decode_spatial eq ?_⟩
  intro t ht
  rw [eq _ ht,Nat.zero_testBit,Bool.or_false]
  cases c : run x t i with
  | false => simp
  | true =>
    have a := trace t (by omega)
    rw [c,eq_comm,decide_eq_true_eq] at a
    have b := trace (t+1) ht
    rw [run,step,localRule,c,decide_eq_false (by omega : ¬(t+1)%2=1)] at b
    simpa using b


/-- As a fraction of the tested interval, at most
(5/4) · (13/16)^n can survive. All arithmetic is integral. -/
theorem hit_density (s n : Nat) :
    4 * 8^n * count s n (survives n) ≤ 5 * 13^n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => rw [fibonacci_count];decide
    | 1 => rw [fibonacci_count];decide
    | n+2 =>
      have a := ih (n+1) (by omega)
      have b := ih n (by omega)
      rw [recurrence,Nat.mul_add,
        @Nat.pow_succ' 8 (n+1),Nat.mul_left_comm 4 8,
        Nat.mul_assoc 8,Nat.mul_assoc 8,
        @Nat.pow_succ' 8 n,Nat.mul_left_comm 4 8,
        Nat.mul_assoc 8,Nat.mul_assoc 8,
        @Nat.pow_succ' 13 (n+1),@Nat.pow_succ' 13 n]
      rw [@Nat.pow_succ' 8 n,Nat.mul_left_comm 4 8,Nat.mul_assoc 8,@Nat.pow_succ' 13 n] at a
      omega

private theorem single_count (n : Nat) (p : Nat → Bool)
    (unique : ∀ j < n, ∀ k < n, p j = true → p k = true → j=k) :
    (List.range n).countP p ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.countP_append]
    by_cases yes : p n = true
    · have off : (List.range n).countP p = 0 := by
        apply List.countP_eq_zero.mpr
        intro j hj on
        have hi := List.mem_range.mp hj
        have eq := unique j (by omega) n (by omega) on yes
        omega
      simp [off,yes]
    simpa [yes] using ih (fun j a k b => unique j (by omega) k (by omega))

private theorem union_count (l : List Nat) (p q r : Nat → Bool)
    (union : ∀ j, p j = true → q j = true ∨ r j = true) :
    l.countP p ≤ l.countP q + l.countP r := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.countP_cons]
    have ua := union a
    by_cases hit : p a = true
    · rcases ua hit with yes|yes <;> simp [yes,hit] <;> omega
    simp [hit]
    omega

private theorem list_count (f : Nat → Nat) (n : Nat)
    (inj : ∀ j < n, ∀ k < n, f j = f k → j=k) (l : List Nat) :
    (List.range n).countP (fun j => decide (f j ∈ l)) ≤ l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have one := single_count n (fun j => decide (f j = a)) (by
      intro j hj k hk u v
      exact inj j hj k hk ((of_decide_eq_true u).trans (of_decide_eq_true v).symm))
    have add := union_count (List.range n)
      (fun j => decide (f j ∈ a::l)) (fun j => decide (f j = a))
      (fun j => decide (f j ∈ l)) (by simp)
    rw [List.length_cons]
    omega

private theorem distinct (s n : Nat) (j : Nat) (hj : j < n) (k : Nat) (hk : k < n)
    (same : (s+j)%n=(s+k)%n) : j=k := by
  have eq (v : Nat) (hv : v < n) :
      ((s+v)%n + (n-s%n))%n = v := by
    rw [← Nat.mod_add_mod s n v,Nat.mod_add_mod,show s%n+v+(n-s%n)=v+n by
      have := Nat.mod_lt s (by omega : 0 < n)
      omega,Nat.add_mod_right,Nat.mod_eq_of_lt hv]
  exact (eq j hj).symm.trans (by rw [same,eq k hk])

/-- The count uses distinct low-bit residues in any interval of length 2^n. -/
theorem residue_count (s n : Nat) (l : List Nat) :
    count s n (fun z => decide (z % 2^n ∈ l)) ≤ l.length :=
  list_count _ _ (distinct s _) l

theorem residue_word {z : Nat} (code : Encodes x i z) :
    z % 2^n = leftWord x i n := by
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_mod_two_pow,leftWord]
    by_cases lt : j < n
    · rw [word_bit _ _ lt,Int.zero_add,code,decide_eq_true lt,Bool.true_and]
    rw [decide_eq_false lt,Bool.false_and,Nat.testBit_lt_two_pow
      (Nat.lt_of_lt_of_le (short _ _ _) (Nat.pow_le_pow_right (by decide) (by omega)))]

/-- A necessary residue test for an integer to produce 2n+1 alternating
samples starting at a low, under some choice of the right ray. -/
def candidate (n z : Nat) := decide (z % 2^(2*n) ∈ cover n)

theorem candidate_necessary {z : Nat} (code : Encodes x i z)
    (trace : ∀ t ≤ 2*n, run x t i = decide (t%2 = 1)) :
    candidate n z = true := by
  have eq := residue_word (n:=2*n) code
  rw [candidate,decide_eq_true_eq,eq]
  exact cover_complete trace

/-- In every interval of 4^n integers at most 7·(13/10)^n pass the
two-sided necessary test, a fraction at most 7·(13/40)^n. -/
theorem candidate_count (s n : Nat) :
    count s (2*n) (candidate n) * 10^n ≤ 7 * 13^n := by
  have h := residue_count s (2*n) (cover n)
  exact Nat.le_trans (Nat.mul_le_mul_right _ h) (cover_size n)

end Rule30.Center.Survivors
