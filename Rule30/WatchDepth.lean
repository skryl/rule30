import Rule30.WatchRises

/-!
A depth and a word are both directly readable from the same raw
suffix. At an even word, twenty-five bits at its beginning suffice
to determine the entire change of depth on the next pass.
-/
namespace Rule30.Watched.Control.Edge

def rises (z : Nat) :=
  if z%2^7≠packed 1 0 then 0
  else if z%2^14≠packed 2 0 then 1
  else if z%2^21≠packed 3 0 then 2 else 3

theorem small (z : Nat) : rises z≤3 := by
  unfold rises
  split <;> (try split) <;> (try split) <;> decide

theorem local_count (x : Nat) : rises (pass x)=rises (pass (x%2^25)) := by
  have e : pass x%2^21=pass (x%2^25)%2^21 := (act_match 3 (initial x (21+3+1))).clip
  rw [rises,rises,e,show pass x%2^14=pass (x%2^25)%2^14 by omega,
    show pass x%2^7=pass (x%2^25)%2^7 by omega]

theorem stretch (z : Nat) : packed (rises z) (z >>> (7*rises z))=z := by
  unfold rises
  split <;> (try split) <;> (try split) <;> simp [packed,block,Nat.shiftRight_eq_div_pow] at * <;> omega

theorem leftOver {z : Nat} (h : z%2^28 ≠ packed 4 0) :
    (z >>> (7*rises z))%128≠50 := by
  unfold rises
  split <;> (try split) <;> (try split) <;> simp [packed,block,Nat.shiftRight_eq_div_pow] at * <;> omega

theorem exact_count {x : Nat} (h : x.testBit 0=false) (v : x%128≠50) :
    split (pass x)=(rises (pass x),pass x >>> (7*rises (pass x))) := by
  have u := unique _ (leftOver (bound v h)) (rises (pass x))
  rw [stretch] at u
  exact u

theorem add_depth (n k x : Nat) : packed (n+k) x=packed n (packed k x) := by
  induction n with
  | zero => rw [Nat.zero_add,packed]
  | succ n ih => rw [Nat.succ_add,packed,ih,packed]

theorem exposed (n x : Nat) : packed n x >>> (7*n)=x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ,Nat.add_comm (7*n) 7,Nat.shiftRight_add,packed,
      show block (packed n x) >>> 7=packed n x by rw [block,Nat.shiftRight_eq_div_pow];omega,ih]

theorem count (n x : Nat) {i : Nat} (h : i<n) :
    (packed n x >>> (7*i))%128=50 := by
  rw [show n=i+(n-i-1+1) by omega,add_depth,exposed,packed,block];omega

theorem payload (n x i : Nat) :
    state 0 (packed n x) (1+↑(7*n+i))=x.testBit i := by
  rw [Watched.right,←Nat.testBit_shiftRight,exposed]

end Rule30.Watched.Control.Edge
