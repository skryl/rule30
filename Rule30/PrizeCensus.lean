import Rule30.PrizeAutomata
import Rule30.PrizeSuffix

/-!
A kernel census of forced DFAO states without a table of witnesses.
For prefix p, appending every suffix of length d reads the contiguous
block starting at p*2^d. Prefixes that reach the same state agree on
every such block within the sample.

The first 2047 positive prefixes have complete levels 0 through 4.
For the next 2048 prefixes only levels 0 through 3 fit. On taking an
early prefix we mark both its long and short signature. A later
prefix with that same state will therefore be skipped, even if only
the short signature fits. Hash collisions can only lower the count.
-/
namespace Rule30.PrizeCensus
open PrizeAutomata PrizeLinear

private def slice (data p w : Nat) := (data >>> (p*w)) % 2^w

private def key (data p : Nat) :=
  slice data p 1 + 2*slice data p 2 + 8*slice data p 4 + 128*slice data p 8

-- The first 15 response bits occupy the low key range. For the full
-- 31-bit signature use a disjoint 18-bit hash chosen by a finite search.
private def index (data p : Nat) :=
  if p < 2048 then 32768 + ((key data p * 10180 + slice data p 16) % 262144)
  else key data p

private def mark (data p bits : Nat) := bits ||| (1 <<< key data p) ||| (1 <<< index data p)

private def census (data : Nat) : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, c => c
  | n+1, p, bits, c =>
    if bits.testBit (index data p) then census data n (p+1) bits c
    else census data n (p+1) (mark data p bits) (c+1)

variable {m : Nat} {M : Machine m} {p q : Nat}

private theorem append (M : Machine m) {t : Nat} (pos : 0 < t) (b : Bool) :
    M.state (2*t+b.toNat) = M.step (M.state t) b := by
  have := b.toNat_le
  rw [Machine.state, dif_neg (by omega), show (2*t+b.toNat)/2 = t by omega]
  cases b <;> simp

private theorem suffix (hp : 0 < p) (hq : 0 < q) (eq : M.state p = M.state q)
    (d v : Nat) (lt : v < 2^d) : M.state (p*2^d+v) = M.state (q*2^d+v) := by
  induction d generalizing v with
  | zero =>
    have hz := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ lt)
    simpa [hz] using eq
  | succ d ih =>
    rw [Nat.pow_succ] at lt
    let b := decide (v%2=1)
    have digit : b.toNat = v%2 := by
      by_cases odd : v%2=1
      · simp [b,odd]
      · simp [b,odd,show v%2=0 by omega]
    have times (u : Nat) : u*2^(d+1)+v = 2*(u*2^d+v/2)+b.toNat := by
      rw [Nat.pow_succ, ← Nat.mul_assoc]
      omega
    have pp := Nat.mul_pos hp (Nat.two_pow_pos d)
    have qq := Nat.mul_pos hq (Nat.two_pow_pos d)
    rw [times p, times q, append M (by omega), append M (by omega),
        ih (v/2) (by omega)]

private theorem slice_eq (correct : M.Correct 32768)
    (hp : 0 < p) (hq : 0 < q) (eq : M.state p = M.state q)
    (d : Nat) (pu : (p+1)*2^d ≤ 32768) (qu : (q+1)*2^d ≤ 32768) :
    slice (history 32768) p (2^d) = slice (history 32768) q (2^d) := by
  apply Nat.eq_of_testBit_eq
  intro v
  simp only [slice, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases small : v < 2^d
  · rw [Nat.succ_mul] at pu qu
    have lp : p*2^d+v < 32768 := by omega
    have lq : q*2^d+v < 32768 := by omega
    rw [history_bit lp,history_bit lq]
    unfold center
    rw [← correct _ lp, ← correct _ lq, suffix hp hq eq d v small]
  · simp [small]

private theorem key_eq (correct : M.Correct 32768)
    (hp : 0 < p) (lt : p < q) (small : q < 4096) (eq : M.state p = M.state q) :
    key (history 32768) p = key (history 32768) q := by
  have a := slice_eq correct hp (by omega) eq 0 (by omega) (by omega)
  have b := slice_eq correct hp (by omega) eq 1 (by omega) (by omega)
  have c := slice_eq correct hp (by omega) eq 2 (by omega) (by omega)
  have d := slice_eq correct hp (by omega) eq 3 (by omega) (by omega)
  simp only [Nat.reducePow] at a b c d
  rw [key, key, a,b,c,d]

private theorem mark_state (correct : M.Correct 32768)
    (hp : 0 < p) (lt : p < q) (small : q < 4096) (eq : M.state p = M.state q)
    (bits : Nat) :
    (mark (history 32768) p bits).testBit (index (history 32768) q) = true := by
  have same := key_eq correct hp lt small eq
  have self (u : Nat) : ((1 : Nat) <<< u).testBit u = true := by
    simp [Nat.testBit_shiftLeft,Nat.testBit_zero]
  rw [mark,Nat.testBit_or,Nat.testBit_or]
  by_cases early : q < 2048
  · have last := slice_eq correct hp (by omega) eq 4 (by omega) (by omega)
    simp only [Nat.reducePow] at last
    have both : index (history 32768) p = index (history 32768) q := by
      rw [index,index,if_pos (by omega),if_pos early,same,last]
    rw [both,self,Bool.or_true]
  · have late : index (history 32768) q = key (history 32768) q :=
      if_neg early
    rw [late,same,self]
    simp

private theorem budget (correct : M.Correct 32768) {n bits c : Nat} {free : List Nat}
    (hp : 0 < p) (limit : p+n ≤ 4096)
    (avail : ∀ q, p ≤ q → q < 4096 →
      bits.testBit (index (history 32768) q) = false → (M.state q).val ∈ free) :
    census (history 32768) n p bits c ≤ c + free.length := by
  induction n generalizing p bits c free with
  | zero => simp [census]
  | succ n ih =>
    rw [census]
    split
    · exact ih (by omega) (by omega) (fun q h => avail q (by omega))
    · rename_i fresh
      have keep := avail p (Nat.le_refl _) (by omega) (by simpa using fresh)
      have still (q : Nat) (later : p+1 ≤ q) (small : q < 4096)
          (off : (mark (history 32768) p bits).testBit (index (history 32768) q) = false) :
          (M.state q).val ∈ free.erase (M.state p).val := by
        have ne : (M.state q).val ≠ (M.state p).val := by
          intro eq
          rw [mark_state correct hp later small (Fin.ext eq.symm)] at off
          contradiction
        rw [List.mem_erase_of_ne ne]
        apply avail q (by omega) small
        rw [mark,Nat.testBit_or,Nat.testBit_or] at off
        simp only [Bool.or_eq_false_iff] at off
        exact off.1.1
      have h := ih (c:=c+1) (by omega) (by omega) still
      rw [List.length_erase_of_mem keep] at h
      have := List.length_pos_of_mem keep
      omega

set_option maxRecDepth 200000 in
set_option maxHeartbeats 60000000 in
private theorem count : census (history 32768) 4095 1 0 0 = 3919 := by
  rw [show history 32768 = trace 32768 1 1 0 from (trace_ok 32768 0).symm]
  decide +kernel

/-- At least 3919 states are needed for the center function on
canonical binary inputs of at most 15 bits. -/
theorem center_32768 (correct : M.Correct 32768) : 3919 ≤ m := by
  have h := budget correct (p:=1) (n:=4095) (bits:=0) (c:=0) (free:=List.range m)
    (by decide) (by decide) (fun q _ _ _ => List.mem_range.mpr (M.state q).isLt)
  rwa [count,List.length_range,Nat.zero_add] at h

end Rule30.PrizeCensus
