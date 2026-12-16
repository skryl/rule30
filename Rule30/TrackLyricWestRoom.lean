import Rule30.TrackLyricWestSlots

/-! Every virtual or authentic launch has a slot large enough for both
photographs, and each calibrated first nonzero pair is within it. -/
namespace Rule30.TrackLyric.West.Slots
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass
open TrackPairRead (size)
set_option Elab.async false
set_option maxHeartbeats 750000
set_option maxRecDepth 1000

variable {p : CTS.Program} {w v : Word} {q n k i : Nat}

theorem radix (h : q+(Queue.body w+1)=scale k v) : 8^k≤8^(Empty.width q) := by
  obtain ⟨m,b⟩ := Digits.coding h (Digits.fits q)
  have a : Digits.packed (Empty.width q) q≤Digits.mask (Empty.width q) :=
    Nat.and_le_right
  have l : 8^k≤8^k*(2*m+1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have := Digits.columns (Empty.width q)
  omega

theorem power (h : q+(Queue.body w+1)=scale k v) : 8^k≤8*(q+1) := by
  apply Nat.le_trans (radix h)
  rw [Empty.width,Nat.pow_succ']
  apply Nat.mul_le_mul_left
  rw [show (8:Nat)=2^3 by rfl,←Nat.pow_mul]
  have y : 2^q.log2≤q+1 := by
    by_cases g : q=0
    · subst q;rw [show Nat.log2 0=0 by exact Nat.eq_zero_of_le_zero (Nat.log2_le_self 0)];decide
    exact Nat.le_succ_of_le ((Nat.le_log2 g).mp (Nat.le_refl _))
  exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega : 3*(q.log2/3)≤q.log2)) y

theorem space (p : CTS.Program) (h : q+(Queue.body w+1)=scale k v) :
    TrackPairRead.size (Queue.panel p) (3*k)<span p q := by
  have z := Nat.mul_le_mul_left (period p) (power h)
  rw [Nat.mul_left_comm (period p) 8] at z
  apply Nat.lt_of_le_of_lt _ (beyond p q)
  rw [TrackPairRead.size,Nat.pow_add,Nat.pow_mul,show (2:Nat)^3=8 by rfl,show (2:Nat)^2=4 by rfl,
    ←period,←Nat.mul_assoc (period p) (8^k) 4,block,Nat.mul_assoc 64]
  omega

theorem dateBound (p : CTS.Program) (h : q+(Queue.body w+1)=scale k v) :
    q+7*8^k<base p q := by
  have g : 64*(q+1)≤block p*(q+1) :=
    Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (positive p))
  have a := Nat.lt_of_le_of_lt g (beyond p q)
  have e : span p q≤base p q := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have := power h
  omega

end Rule30.TrackLyric.West.Slots
