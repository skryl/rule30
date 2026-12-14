import Rule30.RescanLanes

/-!
Each verification group evaluates sixteen samples together. The low
2618 bits suffice at the first observation. Every pass needs 373 more
input bits than output bits. Spacing 3072 keeps these ranges apart.
-/
namespace Rule30.Sensor.Rescan

private theorem band (f : Nat → Nat) (h : ∀ i j, 3072≤j → (f i).testBit j=false)
    (n i j : Nat) (hj : j<3072) :
    (bundle f n).testBit (3072*i+j)=(decide (i<n) && (f i).testBit j) := by
  induction n with
  | zero => simp [bundle]
  | succ n ih =>
    rw [bundle,Nat.testBit_or,ih,Nat.testBit_shiftLeft]
    by_cases small : i<n
    · rw [decide_eq_false (by omega : ¬3072*i+j≥3072*n),decide_eq_true small,
        decide_eq_true (by omega : i<n+1)]
      simp
    by_cases eq : i=n
    · rw [eq,show 3072*n+j-3072*n=j by omega];simp
    rw [h n _ (by omega),decide_eq_false small,decide_eq_false (by omega : ¬i<n+1)]
    simp

private theorem atBand (f : Nat → Nat) (h : ∀ i j, 3072≤j → (f i).testBit j=false)
    {i j : Nat} (hi : i<16) (hj : j<3072) :
    (bundle f 16).testBit (3072*i+j)=(f i).testBit j := by
  rw [band f h _ _ _ hj,decide_eq_true hi,Bool.true_and]

theorem bounded (u : Nat) : data u<2^13 := Nat.mod_lt _ (by decide)

private theorem shortPacked (u j : Nat) (hj : 3072≤j) : (packed u).testBit j=false := by
  rw [packed,Nat.testBit_or,Nat.testBit_shiftLeft,
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (bounded u)
      (Nat.pow_le_pow_right (by decide) (show 13≤j-4 by omega))),
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show 5<2^3 by decide)
      (Nat.pow_le_pow_right (by decide) (show 3≤j by omega)))]
  simp

set_option exponentiation.threshold 3000 in
private theorem mask (j : Nat) : low.testBit j=decide (j<2618) := by
  rw [low,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow_sub_one]

private theorem lowBits {i j : Nat} (hi : i<16) (hj : j<3072) :
    (bundle (fun _ => low) 16).testBit (3072*i+j)=decide (j<2618) := by
  rw [atBand _ (by intros u k hk;rw [mask];exact decide_eq_false (by omega)) hi hj,mask]

set_option exponentiation.threshold 400 in
private theorem cap (j : Nat) (hj : 373≤j) : (prefixBits false).testBit j=false :=
  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show prefixBits false<2^373 by decide +kernel)
    (Nat.pow_le_pow_right (by decide) hj))

def Slice (z x i b : Nat) : Prop := ∀ j, j<b → z.testBit (3072*i+j)=x.testBit j

variable {z x i b : Nat}

theorem start (a i : Nat) (hi : i<16) :
    Slice (batch a 0) (packed (16*a+i)) i 2618 := by
  intro j hj
  exact atBand (fun k => packed (16*a+k)) (fun _ => shortPacked _) hi (by omega)

private theorem aligned {j : Nat} (hi : i<16) (hj : j<373) :
    ((z &&& bundle (fun _ => low) 16) <<< 373).testBit (3072*i+j)=false := by
  rw [Nat.testBit_shiftLeft,Nat.testBit_and]
  cases i with
  | zero => rw [decide_eq_false (by omega : ¬3072*0+j≥373),Bool.false_and]
  | succ i =>
    rw [show 3072*(i+1)+j-373=3072*i+(2699+j) by omega,
      lowBits (by omega) (by omega),decide_eq_false (by omega : ¬2699+j<2618)]
    simp

theorem Slice.prepend (s : Slice z x i b) (hi : i<16) (hb : b≤2618) :
    Slice (introBits z) (prefixBits false ||| (x <<< 373)) i (b+373) := by
  intro j hj
  rw [introBits,Nat.testBit_or,Nat.testBit_or,
    atBand _ (fun _ _ hk => cap _ (by omega)) hi (by omega)]
  by_cases small : j<373
  · rw [aligned hi small,Nat.testBit_shiftLeft,decide_eq_false (by omega : ¬j≥373),
      Bool.false_and]
  rw [Nat.testBit_shiftLeft,Nat.testBit_shiftLeft,
    decide_eq_true (by omega : 3072*i+j≥373),decide_eq_true (by omega : j≥373),
    Bool.true_and,Bool.true_and,Nat.testBit_and,
    show 3072*i+j-373=3072*i+(j-373) by omega,s (j-373) (by omega),
    lowBits hi (by omega),decide_eq_true (by omega : j-373<2618),Bool.and_true]

theorem Slice.tick (s : Slice z x i (b+2)) :
    Slice (Sensor.tick z) (Sensor.tick x) i b := by
  intro j hj
  simp only [Sensor.tick,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_shiftRight,
    show 1+(3072*i+j)=3072*i+(1+j) by omega,show 2+(3072*i+j)=3072*i+(2+j) by omega,
    s j (by omega),s (1+j) (by omega),s (2+j) (by omega)]

theorem Slice.play {n : Nat} (s : Slice z x i (b+2*n)) :
    Slice (Sensor.play z n) (Sensor.play x n) i b := by
  induction n generalizing b with
  | zero => exact s
  | succ n ih =>
    rw [Sensor.play,Sensor.play]
    exact (ih (b:=b+2) (by rw [show b+2+2*n=b+2*(n+1) by omega];exact s)).tick

theorem Slice.pass (s : Slice z x i (b+373)) (hi : i<16) (hb : b+373≤2618) :
    Slice (Rescan.pass z) (update false x) i b := (s.prepend hi hb).play

theorem exactRange (a i n : Nat) (hi : i<16) (hn : n<8) :
    Slice (batch a n) (archive false (packed (16*a+i)) n) i (2618-373*n) := by
  induction n with
  | zero => exact start _ _ hi
  | succ n ih =>
    rw [batch,archive]
    apply Slice.pass _ hi (by omega)
    rw [show 2618-373*(n+1)+373=2618-373*n by omega]
    exact ih (by omega)

theorem exactInput (a i n : Nat) (hi : i<16) (hn : n<8) :
    (batch a n >>> (3072*i)) % 128=archive false (packed (16*a+i)) n % 128 := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [show 128=2^7 by rfl,Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow,
    Nat.testBit_shiftRight]
  by_cases small : j<7
  · rw [exactRange _ _ _ hi hn j (by omega)]
  rw [decide_eq_false small]
  rfl

end Rule30.Sensor.Rescan
