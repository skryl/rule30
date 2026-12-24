import Rule30.BobbinRelayRailTwinStageTurnGatedWestEightWord

/-!
A kernel-checked sample from two launches separated by one far-eastern bit.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight
open Plan.Packed
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

/-- A single change at site 1024 affects the same returning gate.
Only the chosen date is needed for this witness. -/
theorem response : site (seed 0) 0 704≠site (seed (2^1024)) 0 704 := by
  rw [bitAt,bitAt]
  decide +kernel

theorem single (q : Nat) (i : Int) : seed (2^q) i=
    if i=↑q then !seed 0 i else seed 0 i := by
  by_cases l : i<0
  · rw [seed,seed,if_pos l,if_pos l,if_neg (by omega)]
  rw [seed,seed,if_neg l,if_neg l,Nat.testBit_two_pow]
  by_cases w : i=↑q
  · simp [w]
  simp [w,show i.toNat≠q by omega,show q≠i.toNat by omega]

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight
