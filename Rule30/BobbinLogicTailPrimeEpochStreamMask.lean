import Rule30.BobbinLogicTailPrimeEpochStreamTiles

/-!
A 65,536-bit set of instruction words, indexed by the words themselves.
Compacting alternate bits turns the lowest bit of each index into its
highest bit. Hence one set operation rotates every represented program.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
namespace Field.Pair.Prime.Epoch.Half.Memory.Program.Stream

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 65536

variable {m n k d b c j i : Nat}

def pull (k z : Nat) :=
  let d := 2^k
  let a := tiles (4*d) (2^(14-k)) (2^d-1)
  let b := tiles (4*d) (2^(14-k)) ((2^d-1) <<< d)
  (z &&& a) ||| ((z >>> d) &&& b)

private def gap (d j : Nat) := 2*d*(j/d)+j%d

private theorem gapAdd (hd : 0<d) (i j : Nat) :
    gap d (2*d*i+j)=4*d*i+gap d j := by
  rw [gap,show 2*d*i=d*(2*i) by ac_rfl,Nat.mul_add_div hd,Nat.mul_add_mod,
    Nat.mul_add,show 2*d*(2*i)=4*d*i by
      rw [show 4=2*2 by decide];ac_rfl,Nat.add_assoc,gap]

private theorem gapSmall (hj : j<2*d) :
    gap d j = if j<d then j else d+j := by
  unfold gap
  split
  next h => rw [Nat.div_eq_of_lt h,Nat.mod_eq_of_lt h,Nat.mul_zero,Nat.zero_add]
  next h =>
    have e : j/d=1 := by
      apply Nat.div_eq_of_lt_le <;> omega
    have q := Nat.div_add_mod j d
    rw [e,Nat.mul_one] at q
    rw [e,Nat.mul_one];omega

private theorem pullBit (hk : k<15) (hj : j<32768) (z : Nat) :
    (pull k z).testBit (gap (2^(k+1)) j) = z.testBit (gap (2^k) j) := by
  let d := 2^k
  have hd : 0<d := Nat.pow_pos (by decide)
  have hi : j/(2*d)<2^(14-k) := by
    apply (Nat.div_lt_iff_lt_mul (by omega)).2
    rw [show 2*d=2^(k+1) by rw [Nat.pow_succ,Nat.mul_comm],←Nat.pow_add,
      show 14-k+(k+1)=15 by omega]
    exact hj
  let i := j/(2*d)
  let r := j%(2*d)
  have hr : r<2*d := Nat.mod_lt _ (by omega)
  have hl : r<4*d := by omega
  have f : gap (2^(k+1)) j=4*d*i+r := by
    rw [Nat.pow_succ,Nat.mul_comm (2^k),gap,←Nat.mul_assoc 2 2 d]
  have g : gap d j=4*d*i+gap d r := by
    exact (congrArg (gap d) (Nat.div_add_mod j (2*d)).symm).trans (gapAdd hd _ _)
  have a : 2^d-1<2^(4*d) := Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.pow_pos (by decide)) (by decide))
    (Nat.pow_le_pow_right (by decide) (by omega))
  have b : (2^d-1) <<< d<2^(4*d) := by
    rw [Nat.shiftLeft_eq]
    have h := Nat.mul_lt_mul_of_pos_right (Nat.sub_lt (Nat.pow_pos (by decide) : 0<2^d)
      (by decide : 0<1)) (Nat.pow_pos (by decide) : 0<2^d)
    rw [←Nat.pow_add] at h
    exact Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (by omega))
  rw [pull,f,g,Nat.testBit_or,Nat.testBit_and,Nat.testBit_and,Nat.testBit_shiftRight,
    tiled a hi hl,tiled b hi hl,Nat.testBit_shiftLeft,Nat.testBit_two_pow_sub_one,
    Nat.testBit_two_pow_sub_one,gapSmall hr]
  by_cases l : r<d
  · simp [l,show ¬r≥d by omega]
  simp [l,show r≥d by omega,show r-d<d by omega,show 2^k+(4*d*i+r)=4*d*i+(d+r) by omega]

def compact (z : Nat) : Nat → Nat
  | 0 => z
  | k+1 => pull k (compact z k)

private theorem compactBit (hk : k≤15) (hj : j<32768) (z : Nat) :
    (compact z k).testBit (gap (2^k) j)=z.testBit (2*j) := by
  induction k with
  | zero => simp [compact,gap,Nat.mod_one]
  | succ k ih => rw [compact,pullBit hk hj,ih (by omega)]

theorem alternate (hj : j<32768) (z : Nat) :
    (compact z 15).testBit j=z.testBit (2*j) := by
  have h := compactBit (Nat.le_refl 15) hj z
  rwa [gap,Nat.div_eq_of_lt hj,Nat.mod_eq_of_lt hj,Nat.mul_zero,Nat.zero_add] at h

def shift (z : Nat) :=
  (compact z 15 &&& (2^32768-1)) ||| (compact (z >>> 1) 15 <<< 32768)

def turn (c : Nat) := c/2 + 32768*(c%2)

theorem shifted (hc : c<65536) (z : Nat) (h : (shift z).testBit c=true) :
    ∃ b, b<65536 ∧ turn b=c ∧ z.testBit b=true := by
  rw [shift,Nat.testBit_or,Nat.testBit_and,Nat.testBit_two_pow_sub_one,
    Nat.testBit_shiftLeft] at h
  by_cases l : c<32768
  · exact ⟨2*c,by omega,by unfold turn;omega,by
      simpa [l,show ¬c≥32768 by omega,alternate l] using h⟩
  refine ⟨1+2*(c-32768),by omega,by unfold turn;omega,?_⟩
  simpa [l,show c≥32768 by omega,alternate (show c-32768<32768 by omega)] using h

end Field.Pair.Prime.Epoch.Half.Memory.Program.Stream
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
