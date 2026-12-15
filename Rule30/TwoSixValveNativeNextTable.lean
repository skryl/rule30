import Rule30.TwoSixValveNativeNextPacked

/-! Closed, bit-parallel cycle calculations on the short eastern suffix. -/
namespace Rule30.Two.Six.Valve.Native.Next
open Packet (evolve)
open Plan.Packed (bit)
open Batch (base dest initial_tracks final_tracks)
set_option maxRecDepth 24000
set_option maxHeartbeats 3000000

private theorem shifts (i : Fin 13) :
    (Batch.sweep base (2^i.val) ^^^ base) >>> (16*index i)=65535 := by
  decide +revert +kernel

private theorem full : Batch.sweep base (2^13)=base := by decide +kernel

private theorem arrives : Batch.launch 13=dest := by decide +kernel

theorem rightmost (c : Case) (i : Fin 13) :
    (evolve (start c) (2^i.val) ^^^ start c) >>> index i=1 := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_shiftRight,Nat.testBit_xor,
    ←((initial_tracks c).after _).eq,←(initial_tracks c).eq]
  have p := congrArg (fun u : Nat => u.testBit (16*j+c.val)) (shifts i)
  simp only [Nat.testBit_shiftRight,Nat.testBit_xor,
    show 16*index i+(16*j+c.val)=16*(index i+j)+c.val by omega] at p
  refine p.trans ?_
  cases j with
  | zero => decide +revert +kernel
  | succ j =>
    have h : 65535<2^(16*(j+1)+c.val) :=
      Nat.lt_of_lt_of_le (show 65535<2^16 by decide) (Nat.pow_le_pow_right (by decide) (by omega))
    rw [Nat.testBit_lt_two_pow h,Nat.testBit_lt_two_pow (Nat.one_lt_two_pow (by omega))]

theorem period (c : Case) : evolve (start c) (2^13)=start c := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [←((initial_tracks c).after _).eq,full,(initial_tracks c).eq]

theorem used (c : Case) : date c<2^13 ∧ evolve (start c) (date c)=word c := by
  obtain ⟨q,y⟩ := Batch.dates c
  refine ⟨q,?_⟩
  have t := Batch.launch_tracks c 13 (by decide)
  rw [arrives,y] at t
  apply Nat.eq_of_testBit_eq
  intro j
  rw [←t.eq,(final_tracks c).eq]

end Rule30.Two.Six.Valve.Native.Next
