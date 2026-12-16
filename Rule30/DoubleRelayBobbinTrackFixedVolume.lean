import Rule30.DoubleRelayBobbinTrackFixedEscape

/-! A conservative numerical lower bound for the fixed interpreter.
Each simulated instruction forces at least two passes. Once the first
local pass produces padding, the padding mass increases by at least
2^26 per pass. These costs are for this compiler. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Fixed
set_option Elab.async false

theorem base : (Weave.Counter.Small.symbols Universal.size).B=2^21 := by
  rw [Universal.size_eq]
  change 2^(((3*(312*719)+2).log2+1)+1)=_
  have a : 19≤(3*(312*719)+2).log2 := (Nat.le_log2 (by decide)).mpr (by decide)
  have b : (3*(312*719)+2).log2<20 := (Nat.log2_lt (by decide)).mpr (by decide)
  have e : Nat.log2 (3*(312*719)+2)=19 := by omega
  rw [e]

theorem capacity_min : 2^26≤Binary.amplification Universal.program := by
  have h := (Weave.Counter.Small.symbols Universal.size).capacity_min
    (Weave.Counter.Small.machine Universal.program)
  rw [base] at h
  exact Nat.le_trans (by decide : 2^26≤2+32*2^21) h

theorem payload_min : 2^51≤P.length := by
  rw [P,Binary.payload,Alphabet.program_length,Alphabet.size,base]
  have t : 2^51=16*2^21*2^26 := by decide
  rw [t]
  apply Nat.mul_le_mul_left
  exact capacity_min

theorem volume_min (s : Two.Config (Fin Universal.size)) (j : Nat) :
    2^(52*j+54)≤Binary.volume Universal.program s (2*j) := by
  have g : 2^(52*j)≤Binary.amplification Universal.program^(2*j) := by
    rw [show 52*j=26*(2*j) by omega,Nat.pow_mul]
    exact Nat.pow_le_pow_left capacity_min _
  rw [show 52*j+54=3+(52*j+51) by omega,Nat.pow_add,Nat.pow_add,Binary.volume]
  exact Nat.mul_le_mul_left 8 (Nat.mul_le_mul
    (Nat.le_trans g (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))) payload_min)

variable {m : Nat} (p : Fin m → Two.Instr (Fin m)) (s : Two.Config (Fin m))

theorem peak_min (j : Nat) (h : Binary.Live p s j) :
    Peak (beginState p s) (2^(52*j+54)) :=
  (peak p s j h).lower (volume_min _ j)

theorem delay_min (j : Nat) (h : Binary.Live p s j) {t : Nat}
    (stop : CTS.halted (iterateSource CTS.next (beginState p s) t)) :
    2^(52*j+54)≤t := (peak_min p s j h).time stop

end Rule30.DoubleRelay.Bobbin.Track.Fixed
