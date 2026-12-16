import Rule30.CopperGuardReedSignal

/-! Seven fixed bits suffice to make the eighth the positive
trigger. A low returns the receiver to Rest with a fresh input. -/
namespace Rule30.Copper.GuardReed
open Rotor.Front.Pair.Compass.Queue.Flare
open Center (word_bit)
open Center.Reverse (word short crop)
set_option maxRecDepth 8192
set_option Elab.async false
set_option maxHeartbeats 1300000

open DoubleRelay.Bobbin.Track.Quiet.Beam (veto)

def Head (x : Row) (A : Int) := Base x (A-7) 119 ∧ word x (A-7) 7=8

variable {x : Row} {A : Int} {T : Nat}

theorem rest (h : Head x A) : Rest x (A-7) := by
  have q := Port.shrink x (A-7) 7 4 (by decide)
  rw [h.2] at q
  exact ⟨h.1,q.symm⟩

theorem literal (h : Head x A) : fires x (A-7) ↔ x A=true := by
  have d : ∀w : Fin 256,w.val%128=8 → (w.val=136 ↔ w.val.testBit 7=true) := by
    decide +kernel
  have e := d ⟨_,short x (A-7) 8⟩ ((crop ..).trans h.2)
  dsimp only at e
  rw [word_bit _ _ (by decide),show A-7+↑(7:Nat)=A by omega,
    packed,(rest h).2] at e
  exact (show input x (A-7)=8 ↔ 8+16*input x (A-7)=136 by omega).trans e

theorem rejectHead (h : Head x A) (v : x A=false) :
    Rest (run x 11) (A-7) :=
  reset (rest h) (by rw [literal h,v];decide)

theorem positive (f : Fits T A) (h : Head (run x T) A) :
    Column.Heartbeat.breaks x (due T A) ↔ run x T A=true :=
  (firstCall f (rest h)).trans (literal h)

theorem change (h : Head (run x T) A) : Head (veto x T A) A := by
  constructor
  · intro i l
    rw [veto,if_neg (by omega),h.1 _ l]
  rw [←h.2]
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases v : i<7
  · rw [word_bit _ _ v,word_bit _ _ v,veto,if_neg (by omega)]
  have r := Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_of_not_gt v)
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short ..) r),
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short ..) r)]

theorem vetoed (h : Head (run x T) A) :
    fires (veto x T A) (A-7) ↔ ¬fires (run x T) (A-7) := by
  rw [literal (change h),literal h,veto,if_pos rfl]
  simp

end Rule30.Copper.GuardReed
