import Rule30.PrizeLinear

/-!
Check a first occurrence at all earlier positions in parallel. The mask
for each letter compares a shifted trace against one constant bit.
An OR of the masks marks exactly the starts with a mismatch.
-/
namespace Rule30.PrizeLinear
open Plan.Packed

/-- Traverse the packed orbit once, keeping the position of the center
in m. The all-zero shortcut also forces kernel evaluation of the three
accumulators at each step, avoiding a deep stack of postponed shifts. -/
private def trace : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, y => y
  | n+1, x, m, y => if x+m+y = 0 then 0 else
      trace n ((x <<< 2) ^^^ ((x <<< 1) ||| x)) (m <<< 1) (y ||| (x &&& m))

private theorem collect (s : Nat) :
    history s ||| (Counter.orbit s &&& 2^s) = history (s+1) := by
  rw [Nat.or_comm, history, history, pack]
  congr 1
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_two_pow]
  split
  · rename_i on
    unfold Counter.read at on
    by_cases e : s = i
    · subst i
      simp [on]
    simp [e]
  · rename_i off
    unfold Counter.read at off
    by_cases e : s = i
    · subst i
      simp [off]
    simp [e]

private theorem trace_ok (n s : Nat) :
    trace n (Counter.orbit s) (2^s) (history s) = history (s+n) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    have pos := Nat.two_pow_pos s
    rw [trace, if_neg (by omega), collect,
        show 2^s <<< 1 = 2^(s+1) by rw [Nat.shiftLeft_eq,Nat.pow_succ] <;> rfl, show s+(n+1) = (s+1)+n by omega]
    exact ih (s+1)

private def mismatch (n v p : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => mismatch n v p k ||| ((v >>> k) ^^^ (if p.testBit k then ones n else 0))

private theorem no_mismatch {j n v p w : Nat} (lt : j < n)
    (same : ∀ i < w, v.testBit (j+i) = p.testBit i) :
    (mismatch n v p w).testBit j = false := by
  induction w with
  | zero => simp [mismatch]
  | succ w ih =>
    rw [mismatch, Nat.testBit_or, ih (fun i hi => same i (by omega)),
        Nat.testBit_xor, Nat.testBit_shiftRight, Nat.add_comm w j, same w (by omega)]
    cases p.testBit w <;> simp [lt]

theorem parallel_fresh {r w n : Nat} (fits : r+w ≤ n)
    (check : mismatch n (history n) (history n >>> r) w &&& ones r = ones r) :
    Fresh center r w := by
  intro j hj
  apply Classical.byContradiction
  intro none
  have same (i : Nat) (hi : i < w) :
      (history n).testBit (j+i) = (history n >>> r).testBit i := by
    rw [Nat.testBit_shiftRight, history_bit (by omega), history_bit (by omega)]
    exact Classical.byContradiction fun ne => none ⟨i,hi,ne⟩
  have h := congrArg (fun v => Nat.testBit v j) check
  simp [Nat.testBit_and, hj, no_mismatch (by omega : j < n) same] at h

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 200000 in
private theorem masks :
    (mismatch 32768 (history 32768) (history 32768 >>> 32750) 18 &&&
      ones 32750 = ones 32750) ∧
    history 32768 >>> 32751 = ((history 32768 >>> (⟨2755,by decide⟩ : Fin 32751).val) &&& ones (32768-32751)) := by
  rw [show history 32768 = trace 32768 1 1 0 from (trace_ok 32768 0).symm]
  decide +kernel

/-- The last 18 bits are new. The last 17 already occur at 2755. -/
theorem suffix_32768 : Fresh center 32750 18 :=
  parallel_fresh (by decide : 32750+18 ≤ 32768) masks.1

theorem generator_32768 : Generates center 32768 32751 :=
  check_generator ⟨2755, by decide⟩ masks.2

theorem states_32768 {m : Nat} (gen : Generates center 32768 m) : 32751 ≤ m := by
  obtain ⟨s,next,out,step,correct⟩ := gen
  exact suffix_32768.bound (machine s next step out) (by decide) correct

theorem period_32768 {T p : Nat} (pos : 0 < p) (rep : Center.Repeats Counter.one 0 T p) :
    32751 ≤ T+p := by
  have h : RepeatsBy center (T+p) := by
    refine ⟨T,T+p,by omega,by omega,?_⟩
    intro k
    unfold center
    rw [show T+p+k = T+k+p by omega, rep _ (by omega)]
  exact suffix_32768.bound h (N:=32768) (by decide) (fun _ _ => rfl)

end Rule30.PrizeLinear
