import Rule30.CenterAlternating
import Rule30.Plan.OtherAlarm
import Rule30.Locality

/-!
An integer reduction for the center-column problem.

Bit zero represents the site immediately left of the observed column,
bit one the next site to its left, and so on. A nonzero finite row grows
one bit per step. Its only input from the observed column is the AND
of two consecutive samples. In particular, any tail with isolated ones
induces the same autonomous integer dynamics independently of the right
exterior. Inverting a finite parity trace then gives a sharp obstruction
to 41 alternating samples. Eventual alternation remains open.
-/

namespace Rule30.Center.Boundary
open Plan.OtherAlarm

/-- Autonomous update with a zero immediately beyond bit zero. -/
def next (z : Nat) := (z >>> 1) ^^^ (z ||| (z <<< 1))

/-- Track the left ray under a proposed sequence of center samples. -/
def drivenLeft (z : Nat) (c : Nat → Bool) : Nat → Nat
  | 0 => z
  | t+1 => next (drivenLeft z c t) ^^^ (c t && c (t+1)).toNat

def orbit (z : Nat) : Nat → Nat
  | 0 => z
  | t+1 => next (orbit z t)

/-- All sites strictly left of i, with implicit leading zeros. -/
def Encodes (x : Row) (i : Int) (z : Nat) :=
  ∀ j : Nat, z.testBit j = x (i-1-j)

variable {x : Row} {i : Int} {z n : Nat}

/-- Pack all left sites when at most n can be nonzero. -/
theorem pack_small (blank : ∀ j < i-n, x j = false) :
    ∃ z : Nat, z < 2^n ∧ Encodes x i z := by
  let y : Row := fun j => x (i-1-j)
  let z := Reverse.word y 0 n
  have small : z < 2^n := Reverse.short _ _ _
  have code : Encodes x i z := by
    intro j
    by_cases h : j < n
    · simpa [z,y] using word_bit (k:=j) y 0 h
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le small
        (Nat.pow_le_pow_right (by decide) (by omega : n ≤ j))),blank _ (by omega)]
  exact ⟨z,small,code⟩

/-- An edge n cells to the left gives an n-bit positive integer. -/
theorem pack (edge : Edge x (i-n)) (pos : 0 < n) :
    ∃ z : Nat, 2^(n-1) ≤ z ∧ z < 2^n ∧ Encodes x i z := by
  obtain ⟨z,small,code⟩ := pack_small edge.2
  refine ⟨z,?_,small,code⟩
  apply Nat.le_of_not_lt
  intro lt
  have top := code (n-1)
  rw [Nat.testBit_lt_two_pow lt,show i-1-↑(n-1)=i-n by omega,edge.1] at top
  contradiction

/-- The one potentially missing input to the integer update can be
recovered from the current and following samples of the column. -/
private theorem correction (a b c d : Bool) :
    ((a ^^ b) ^^ (c && localRule b c d)) = localRule a b c := by
  decide +revert

theorem Encodes.step (h : Encodes x i z) :
    Encodes (Rule30.step x) i (next z ^^^ (x i && Rule30.step x i).toNat) := by
  intro j
  rw [Nat.testBit_xor,next,Nat.testBit_xor,Nat.testBit_or,
    Nat.testBit_shiftRight,Nat.testBit_shiftLeft,h,h]
  cases j with
  | zero =>
    have bit (b : Bool) : b.toNat.testBit 0 = b := by cases b <;> rfl
    simp only [bit,Int.natCast_zero,Int.sub_zero,Int.natCast_one,Nat.add_zero,
      Bool.false_and,Bool.or_false,show decide (0 ≥ (1:Nat)) = false by decide,
      Rule30.step,Int.sub_add_cancel]
    exact correction _ _ _ _
  | succ j =>
    have high (b : Bool) : b.toNat.testBit (j+1) = false := by
      apply Nat.testBit_lt_two_pow
      have hu : 2^1 ≤ 2^(j+1) := Nat.pow_le_pow_right (by decide) (by omega)
      cases b <;> simp <;> omega
    rw [high,decide_eq_true (by omega : j+1 ≥ 1),Bool.true_and,h,Bool.xor_false,
      Rule30.step,localRule,show i-1-↑(1+(j+1))=i-1-↑(j+1)-1 by omega,
      show i-1-↑(j+1-1)=i-1-↑(j+1)+1 by omega]

theorem Encodes.follow (h : Encodes x i z) (t : Nat) :
    Encodes (run x t) i (drivenLeft z (fun k => run x k i) t) := by
  induction t with
  | zero => exact h
  | succ t ih => exact ih.step

/-- On each high phase the observed column fixes the low bit as well. -/
theorem Encodes.sample (h : Encodes x i z) (on : x i = true) :
    z.testBit 0 = !Rule30.step x i := by
  simp [h 0,Rule30.step,localRule,on]

/-- The exact alarm from the universality search is equivalent to
consecutive ones in the observed column. -/
theorem alarm_iff (x : Row) (i : Int) :
    pair x (i-1) false true ↔ x i = true ∧ Rule30.step x i = true := by
  rw [pair,Int.sub_add_cancel,Rule30.step,localRule]
  cases x (i-1) <;> cases x i <;> simp

/-- The left ray evolves without forcing whenever highs are isolated. -/
theorem Encodes.through (h : Encodes x i z) (t : Nat)
    (isolated : ∀ s < t, run x s i = true → run x (s+1) i = false) :
    Encodes (run x t) i (orbit z t) := by
  induction t with
  | zero => exact h
  | succ t ih =>
    have off : (run x t i && Rule30.step (run x t) i) = false := by
      cases eq : run x t i with
      | false => rfl
      | true => exact isolated t (by omega) eq
    have h' := (ih (fun s hs => isolated s (by omega))).step
    rw [off,Bool.toNat_false,Nat.xor_zero] at h'
    exact h'

theorem Encodes.autonomous (h : Encodes x i z)
    (isolated : ∀ t, run x t i = true → run x (t+1) i = false) (t : Nat) :
    Encodes (run x t) i (orbit z t) :=
  h.through t (fun s _ => isolated s)

/-- Every candidate on a column with a left edge has a finite integer
witness, with its exact initial width and a forced sample at each high. -/
theorem driven_witness (edge : Edge x (i-n)) (pos : 0 < n)
    {c : Nat → Bool} (trace : ∀ k, run x k i = c k) :
    ∃ z, 2^(n-1) ≤ z ∧ z < 2^n ∧ ∀ t,
      Encodes (run x t) i (drivenLeft z c t) ∧
      (c t = true → (drivenLeft z c t).testBit 0 = !c (t+1)) := by
  obtain ⟨z,lo,hi,code⟩ := pack edge pos
  refine ⟨z,lo,hi,fun t => ?_⟩
  have h := code.follow t
  rw [funext trace] at h
  refine ⟨h,fun on => ?_⟩
  rw [← trace (t+1)]
  exact h.sample ((trace t).trans on)

end Rule30.Center.Boundary

namespace Rule30.Center
open Boundary Alt

variable {T p : Nat}

/-- A periodic center would supply a periodic control and prescribed
outputs on every high phase, starting from an integer of exactly S bits.
The phase is chosen so the first sample is high. -/
theorem center_period_boundary (rep : Repeats Counter.one 0 T p) :
    ∃ (S z : Nat) (c : Nat → Bool), T < S ∧ 2^(S-1) ≤ z ∧ z < 2^S ∧
      c 0 = true ∧ (∀ t, c (t+p) = c t) ∧
      (∀ t, c t = true → (drivenLeft z c t).testBit 0 = !c (t+1)) ∧
      (∀ t, Encodes (run Counter.one (S+t)) 0 (drivenLeft z c t)) := by
  obtain ⟨S,late,on⟩ := later_high single 0 (T+1)
  let c := fun k => run Counter.one (S+k) 0
  obtain ⟨z,lo,hi,h⟩ := driven_witness (single.after S) (by omega) (c:=c)
    (fun k => by rw [← run_add])
  refine ⟨S,z,c,late,lo,hi,on,fun t => ?_,fun t => (h t).2,fun t => ?_⟩
  · unfold c
    rw [← Nat.add_assoc,rep _ (by omega)]
  · rw [run_add]
    exact (h t).1

/-- If a hypothetical cycle has isolated ones, a single autonomous
integer orbit must be odd on a whole infinite arithmetic progression. -/
theorem center_isolated_boundary (rep : Repeats Counter.one 0 T p)
    (isolated : ∀ t ≥ T, run Counter.one t 0 = true → run Counter.one (t+1) 0 = false) :
    ∃ z > 0, ∀ k : Nat, (orbit z (p*k)).testBit 0 = true := by
  obtain ⟨S,late,on⟩ := later_high single 0 (T+1)
  obtain ⟨z,lo,_,code⟩ := pack (single.after S) (by omega)
  have starts (k : Nat) : run Counter.one (S+p*k) 0 = true := by
    induction k with
    | zero => simpa using on
    | succ k ih => rw [Nat.mul_succ,← Nat.add_assoc,rep _ (by omega),ih]
  refine ⟨z,Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) lo,fun k => ?_⟩
  have h := code.autonomous (fun t => by
    rw [← run_add,← run_add,← Nat.add_assoc]
    exact isolated _ (by omega)) (p*k)
  rw [← run_add] at h
  rw [h.sample (starts k),← run,isolated _ (by omega) (starts k)]
  rfl

private theorem alt_off {x : Row} {i : Int} (ph : Phase x i T)
    (t : Nat) (on : run (run x T) t i = true) :
    run (run x T) (t+1) i = false := by
  rw [← run_add] at on ⊢
  let k := t/2
  rcases (show t=2*k ∨ t=2*k+1 by unfold k; omega) with e|e
  · rw [e,(ph k).1] at on
    contradiction
  · rw [show T+(t+1)=T+2*(k+1) by omega,(ph (k+1)).1]

/-- Consecutive even values of this autonomous map are exactly a
visit to residue zero modulo four at the first tick. -/
theorem Boundary.double_even (z : Nat) :
    z % 4 = 0 ↔ z.testBit 0 = false ∧ (Boundary.next z).testBit 0 = false := by
  rw [Boundary.next,Nat.testBit_xor,Nat.testBit_shiftRight,Nat.testBit_or,
    Nat.testBit_shiftLeft]
  simp only [show decide (0 ≥ (1:Nat)) = false by decide,Bool.false_and,
    Bool.or_false,Nat.add_zero,Nat.testBit_succ,Nat.testBit_zero]
  by_cases h : z % 2 = 1 <;> simp [h] <;> omega

/-- The low phase can be aligned within one tick of any proposed
onset. Even times encode the existing right-response sequence exactly.
No two adjacent low bits can both be zero at any time. -/
theorem center_period_two_boundary (rep : Repeats Counter.one 0 T 2) :
    ∃ S z : Nat, T ≤ S ∧ S ≤ T+1 ∧ 0 < S ∧ 2^(S-1) ≤ z ∧ z < 2^S ∧
      (∀ t, Encodes (run Counter.one (S+t)) 0 (orbit z t)) ∧
      (∀ k, (orbit z (2*k)).testBit 0 = !q Counter.one 0 S k) ∧
      (∀ k, (orbit z (2*k+1)).testBit 0 = true) ∧
      (∀ t, orbit z t % 4 ≠ 0) := by
  obtain ⟨S,late,early,ph⟩ := phase single rep
  have pos : 0 < S := by
    by_cases eq : S = 0
    · subst S
      have bad : true = false := (ph 0).1
      contradiction
    omega
  obtain ⟨z,lo,hi,code⟩ := pack (single.after S) pos
  have all (t : Nat) : Encodes (run Counter.one (S+t)) 0 (orbit z t) := by
    rw [run_add]
    exact code.autonomous (alt_off ph) t
  have odd (k : Nat) : (orbit z (2*k+1)).testBit 0 = true := by
    rw [all _ 0,← Nat.add_assoc]
    exact (ph.left k).2
  refine ⟨S,z,late,early,pos,lo,hi,all,fun k => ?_,odd,fun t hit => ?_⟩
  · rw [all _ 0]
    exact (ph.left k).1
  obtain ⟨a,b⟩ := (Boundary.double_even _).mp hit
  change (orbit z (t+1)).testBit 0 = false at b
  let k := t/2
  rcases (show t=2*k ∨ t=2*k+1 by unfold k;omega) with e|e
  · rw [e,odd] at b
    contradiction
  · rw [e,odd] at a
    contradiction

/-- A sufficient target on positive integers alone. -/
theorem center_not_period_two_of_hit
    (hit : ∀ z : Nat, 0 < z → ∃ t, orbit z t % 4 = 0) :
    ¬ Repeats Counter.one 0 T 2 := by
  intro rep
  obtain ⟨_,z,_,_,_,lo,_,_,_,_,avoid⟩ := center_period_two_boundary rep
  obtain ⟨t,h⟩ := hit z (Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) lo)
  exact avoid t h

end Rule30.Center

namespace Rule30.Center.Boundary

/-- Two neighboring temporal words recover the next temporal word to
the left. Bits past the shrinking observation interval are discarded
by the recursion. -/
def decode : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n+1, h, r => h%2 + 2 * decode n ((h >>> 1) ^^^ (h ||| r)) h

private def col (z : Nat) : Nat → Nat → Bool
  | 0, _ => false
  | i+1, t => (orbit z t).testBit i

private theorem previous (z i t : Nat) :
    (col z (i+1) (t+1) ^^ (col z (i+1) t || col z i t)) = col z (i+2) t := by
  rw [col,col,col,orbit,next,Nat.testBit_xor,Nat.testBit_or,
    Nat.testBit_shiftRight,Nat.testBit_shiftLeft,Nat.add_comm 1 i]
  have e : (decide (i ≥ 1) && (orbit z t).testBit (i-1)) = col z i t := by
    cases i with
    | zero => rfl
    | succ k => rw [decide_eq_true (by omega : k+1 ≥ 1),Bool.true_and,col,Nat.add_sub_cancel]
  rw [e,Bool.xor_assoc,Bool.xor_self,Bool.xor_false]

private theorem decode_bit {z n i h r : Nat}
    (left : ∀ t < n, h.testBit t = col z (i+1) t)
    (right : ∀ t < n, r.testBit t = col z i t) (j : Nat) :
    (decode n h r).testBit j = (decide (j < n) && z.testBit (i+j)) := by
  induction n generalizing i h r j with
  | zero => simp [decode]
  | succ n ih =>
    let a := (h >>> 1) ^^^ (h ||| r)
    have above (t : Nat) (ht : t < n) : a.testBit t = col z (i+2) t := by
      rw [← previous]
      unfold a
      rw [Nat.testBit_xor,Nat.testBit_shiftRight,Nat.add_comm 1 t,Nat.testBit_or,
        left _ (by omega),left _ (by omega),right _ (by omega)]
    change (h%2 + 2 * decode n a h).testBit j = _
    cases j with
    | zero =>
      have e : (h%2 + 2 * decode n a h)%2 = h%2 := by omega
      rw [Nat.testBit_zero,e,← Nat.testBit_zero,left _ (by omega),col,orbit,
        decide_eq_true (by omega : 0 < n+1),Bool.true_and,Nat.add_zero]
    | succ j =>
      have e : (h%2 + 2 * decode n a h)/2 = decode n a h := by omega
      rw [Nat.testBit_succ,e,ih (i:=i+1) above (fun t ht => left _ (by omega)),
        show i+1+j=i+(j+1) by omega]
      simp

/-- An n-tick parity trace determines exactly the low n input bits.
This justifies generating admissible traces first, without enumerating
all integers up to the width bound. -/
theorem decode_orbit {z h n : Nat}
    (head : ∀ t < n, h.testBit t = (orbit z t).testBit 0) :
    decode n h 0 = z % 2^n := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [decode_bit (z:=z) (i:=0) head (by intro t _;simp [col]),
    Nat.zero_add,Nat.testBit_mod_two_pow]

open Alt Masks Cycle Reverse

private def reject (b : Bool) (a : Nat) :=
  mask 7 false (!b) ||| pre 7 false (pre 7 true a)

private def prependPair (b : Bool) (h : Nat) := (h <<< 2) ||| (if b then 2 else 3)

/-- Each branch prepends one observation to the right response word,
and two low bits to the left parity trace. A full rejection mask rules
out this suffix for every possible right exterior. -/
private def check (size bound : Nat) : Nat → Nat → Nat → Bool
  | 0, a, h => a == full 7 || decide (bound ≤ decode size h 0)
  | k+1, a, h => a == full 7 ||
      (check size bound k (reject false a) (prependPair false h) &&
       check size bound k (reject true a) (prependPair true h))

variable {x : Row} {i : Int} {T z a k n h bound : Nat}

private theorem reject_step
    (phase : run x (T+2*k) i = false ∧ run x (T+2*k+1) i = true)
    (outside : ¬Member (run x (T+2*(k+1))) i 7 a) :
    ¬Member (run x (T+2*k)) i 7 (reject (q x i T k) a) := by
  intro mem
  rw [Member,reject,Nat.testBit_or,Bool.or_eq_true] at mem
  rcases mem with bad | both
  · have e : q x i T k = !q x i T k := by
      apply mask_ok (by decide : 0 < 7) phase.1
      rw [phase.1]
      exact bad
    exact (Bool.not_eq_self _).mp e.symm
  · apply outside
    rw [show T+2*(k+1)=T+2*k+1+1 by omega]
    have pass {t m : Nat} {b : Bool}
        (v : Member (run x t) i 7 (pre 7 b m)) (bit : run x t i = b) :
        Member (run x (t+1)) i 7 m := by
      rw [← bit] at v
      exact pre_step _ _ _ _ v
    exact pass (pass both phase.1) phase.2

private theorem not_full (outside : ¬Member x i 7 a) : (a == full 7) = false := by
  have ne : a ≠ full 7 := by
    rintro rfl
    apply outside
    rw [Member,full_bit,decide_eq_true (short _ _ _)]
  simp [ne]

private theorem prepend_bit (b : Bool) (h t : Nat) (late : 2 ≤ t) :
    (prependPair b h).testBit t = h.testBit (t-2) := by
  have few : (if b then 2 else 3) < 2^t := by
    have e : 2^2 ≤ 2^t := Nat.pow_le_pow_right (by decide) late
    split <;> omega
  rw [prependPair,Nat.testBit_or,Nat.testBit_shiftLeft,Nat.testBit_lt_two_pow few,
    decide_eq_true late,Bool.true_and,Bool.or_false]

private theorem check_sound
    (ph : ∀ j < n, run x (T+2*j) i = false ∧ run x (T+2*j+1) i = true)
    (len : k ≤ n)
    (even : ∀ k < n, (orbit z (2*k)).testBit 0 = !q x i T k)
    (odd : ∀ k < n, (orbit z (2*k+1)).testBit 0 = true)
    (small : z < 2^(2*n))
    (outside : ¬Member (run x (T+2*k)) i 7 a)
    (bits : ∀ t, 2*k ≤ t → t < 2*n → h.testBit (t-2*k) = (orbit z t).testBit 0)
    (cert : check (2*n) bound k a h = true) : bound ≤ z := by
  induction k generalizing h a with
  | zero =>
    rw [check,not_full outside,Bool.false_or] at cert
    have eq : decode (2*n) h 0 = z := by
      rw [decode_orbit (z:=z) (by
        intro t ht
        simpa using bits t (by omega) ht),Nat.mod_eq_of_lt small]
    rw [eq,decide_eq_true_eq] at cert
    exact cert
  | succ k ih =>
    rw [check,not_full outside,Bool.false_or,Bool.and_eq_true] at cert
    apply ih (h:=prependPair (q x i T k) h) (by omega) (reject_step (ph k (by omega)) outside)
    · intro t low high
      by_cases e : t = 2*k
      · rw [e,Nat.sub_self,even k (by omega)]
        rw [prependPair,Nat.testBit_or,Nat.testBit_shiftLeft]
        cases q x i T k <;> rfl
      by_cases e' : t = 2*k+1
      · rw [e',show 2*k+1-2*k = 1 by omega,odd k (by omega)]
        rw [prependPair,Nat.testBit_or,Nat.testBit_shiftLeft]
        cases q x i T k <;> rfl
      rw [prepend_bit _ _ _ (by omega),show t-2*k-2=t-2*(k+1) by omega]
      exact bits t (by omega) high
    · cases q x i T k
      · exact cert.1
      · exact cert.2

/-- The n nearest initial sites to the left of i. Site i-1 is bit 0. -/
def leftWord (x : Row) (i : Int) (n : Nat) : Nat :=
  word (fun j => x (i-1-j)) 0 n

private theorem bound_of_check (cert : check (2*n) bound n 0 0 = true)
    (samples : ∀ t : Nat, t ≤ 2*n → run x t i = decide (t%2 = 1)) :
    bound ≤ leftWord x i (2*n) := by
  let y : Row := fun j => if i-↑(2*n) ≤ j then x j else false
  have trace (t : Nat) (ht : t ≤ 2*n) : run y t i = decide (t%2 = 1) := by
    rw [← samples t ht]
    exact light_cone (fun j lo _ => if_pos (by omega))
  let z := leftWord x i (2*n)
  have small : z < 2^(2*n) := short _ _ _
  have code : Encodes y i z := by
    intro j
    by_cases lt : j < 2*n
    · unfold z leftWord
      rw [word_bit _ _ lt,Int.zero_add]
      exact (if_pos (by omega)).symm
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le small
      (Nat.pow_le_pow_right (by decide) (by omega : 2*n ≤ j)))]
    exact (if_neg (by omega)).symm
  have all (t : Nat) (ht : t ≤ 2*n) : Encodes (run y t) i (orbit z t) := by
    apply code.through
    intro s hs
    rw [trace _ (by omega),trace _ (by omega),decide_eq_true_eq,decide_eq_false_iff_not]
    omega
  have phase (k : Nat) (lt : k < n) :
      run y (2*k) i = false ∧ run y (2*k+1) i = true := by
    rw [trace _ (by omega),trace _ (by omega),decide_eq_false_iff_not,decide_eq_true_eq]
    omega
  refine check_sound (n:=n) (k:=n) (a:=0) (h:=0) (T:=0) (x:=y) (i:=i)
    (z:=z) (fun j hj => ?_) (by omega) (fun k hk => ?_) (fun k hk => ?_)
    small ?_ (fun t lo hi => by omega) cert
  · simpa using phase j hj
  · have on := (phase k hk).2
    rw [run,step,localRule,(phase k hk).1,Bool.false_or] at on
    rw [all _ (by omega) 0,q,Nat.zero_add,Int.natCast_zero,Int.sub_zero]
    cases h : run y (2*k) (i+1) <;> simpa [h] using on
  · rw [(all _ (by omega)).sample (phase k hk).2,← run,trace _ (by omega),
      decide_eq_false (by omega : ¬ (2*k+1+1)%2 = 1)]
    rfl
  · simp [Member]

/-- Split the final response samples into four groups to keep kernel
memory bounded. Each closed branch checks the remaining bits directly. -/
private theorem combine
    (low : check n bound k (reject false a) (prependPair false h) = true)
    (high : check n bound k (reject true a) (prependPair true h) = true) :
    check n bound (k+1) a h = true := by
  rw [check,low,high,Bool.and_true,Bool.or_true]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private theorem table : check 40 10280866597 20 0 0 = true := by
  apply combine
  · apply combine
    · apply combine <;> decide +kernel
    · decide +kernel
  · decide +kernel

/-- At every origin, temporal alternation from low through the next
40 ticks forces this minimum value on the 40-bit spatial word to the
left. No assumption on either exterior is made. -/
theorem alternating_minimum (samples : ∀ t : Nat, t ≤ 40 → run x t i = decide (t%2 = 1)) :
    10280866597 ≤ leftWord x i 40 :=
  bound_of_check (n:=20) table samples

/-- The obstruction is local. Even far from any edge, a column with
41 alternating samples must see a high site 34 to 40 cells to the left
on the initial row. -/
theorem alternating_distant (trace : ∀ t : Nat, t ≤ 40 → run x t i = decide (t%2 = 1)) :
    ∃ j, i-40 ≤ j ∧ j < i-33 ∧ x j = true := by
  apply Classical.byContradiction
  intro absent
  have lo := alternating_minimum trace
  let y : Row := fun j => if i-33 ≤ j then x j else false
  obtain ⟨z,small,code⟩ := pack_small (n:=33) (x:=y) (i:=i)
    (fun j hj => if_neg (by omega))
  have eq : leftWord x i 40 = z := by
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases short : j < 40
    · rw [leftWord,word_bit _ _ short,Int.zero_add,code]
      unfold y
      split
      · rfl
      · cases e : x (i-1-j) with
        | false => rfl
        | true => exact False.elim (absent ⟨_,by omega,by omega,e⟩)
    rw [leftWord,Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Reverse.short _ _ 40)
        (Nat.pow_le_pow_right (by decide) (by omega : 40 ≤ j))),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le small
        (Nat.pow_le_pow_right (by decide) (by omega : 33 ≤ j)))]
  rw [eq] at lo
  omega

/-- The sharp maximum length of a low-first alternating prefix at
left width 33 is 40. The right ray can be arbitrary and infinite. -/
theorem no_alternating_window (blank : ∀ j < i-33, x j = false) :
    ¬ ∀ t : Nat, t ≤ 40 → run x t i = decide (t%2 = 1) := by
  intro trace
  obtain ⟨j,_,lt,on⟩ := alternating_distant trace
  rw [blank j lt] at on
  exact Bool.false_ne_true on

/-- Coordinates from -41 onward are numbered from bit zero. -/
private def exampleRow (v : Nat) (j : Int) : Bool :=
  if -41 ≤ j then v.testBit (j+41).toNat else false

private theorem example_read (v : Nat) (t : Nat) (ht : t < 41) :
    run (exampleRow v) t 0 = Plan.Packed.bit 1 (Plan.Packed.record 1 v 41) (5*t) 0 := by
  have tracks : Plan.Packed.Tracks 1 v 0 41 (exampleRow v) := by
    intro k _
    simp only [Plan.Packed.bit,exampleRow]
    rw [if_pos (by omega),show ((k:Int)-↑(41:Nat)+41).toNat=k by omega]
    simp
  simpa using (Plan.Packed.record_bit (by decide : 0 < 1) tracks t 0 ht (by decide)).symm

/-- The numerical bound on the initial left word is attained by a
finite seed. No free exterior choices are needed for the witness. -/
theorem alternating_minimum_attained :
    ∃ x : Row, leftWord x 0 40 = 10280866597 ∧
      ∀ t : Nat, t ≤ 40 → run x t 0 = decide (t%2 = 1) := by
  let v := 69745637086088320
  have rows : ∀ t : Fin 41,
      Plan.Packed.bit 1 (Plan.Packed.record 1 v 41) (5*t.val) 0 =
        decide (t.val%2 = 1) := by
    unfold v
    decide +kernel
  refine ⟨exampleRow v,?_,fun t ht => ?_⟩
  · unfold v
    decide +kernel
  rw [example_read _ _ (by omega)]
  exact rows ⟨t,by omega⟩

/-- At left width 33 the forty-first sample is essential. A finite
seed realizes the first 40 alternating samples. -/
theorem alternating_forty_attained :
    ∃ x : Row, (∀ j < -33, x j = false) ∧
      ∀ t : Nat, t < 40 → run x t 0 = decide (t%2 = 1) := by
  let v := 20337688087720192
  have rows : ∀ t : Fin 40,
      Plan.Packed.bit 1 (Plan.Packed.record 1 v 41) (5*t.val) 0 =
        decide (t.val%2 = 1) := by
    unfold v
    decide +kernel
  refine ⟨exampleRow v,fun j lt => ?_,fun t ht => ?_⟩
  · unfold exampleRow
    split
    · have zeros : ∀ k : Fin 8, v.testBit k.val = false := by
        unfold v
        decide +kernel
      exact zeros ⟨(j+41).toNat,by omega⟩
    rfl
  rw [example_read _ _ (by omega)]
  exact rows ⟨t,ht⟩

end Rule30.Center.Boundary
