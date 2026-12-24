import Rule30.BobbinRelayRailTwinStageTurnGatedWestEightWindow

/-!
Check masked transitions, one old rank at a time.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight
open Plan.Packed
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

def confirms (n : Nat) (test : Nat → Bool) (r : Nat → Nat) (k : Nat) :=
  table (fun i => striped i 16) (fun v => test v || decide (r v≠k)) n 0 |||
  table fresh (fun v => decide (r v<k)) n 0

theorem confirmsBit {j : Nat} (h : j<side) (n : Nat) (a : n≤9) (test : Nat → Bool)
    (r : Nat → Nat) (k : Nat) (g : confirms n test r k=ones side)
    (e : r (j%2^n)=k) :
    test (j%2^n) || decide (r (advance j%2^n)<r (j%2^n)) := by
  have m : (confirms n test r k).testBit j=true := by
    rw [g,ones_bit,decide_eq_true h]
  rw [confirms,Nat.testBit_or,
    look _ _ h n j (fun i l => stripe i 16 _ (by omega) h),
    look _ _ h n (advance j) (fun i l => freshBit h _ (by omega)),←e] at m
  simpa using m

theorem small : ∀i : Fin 6, confirms 6 uses useRank i.val=ones side := by
  decide +kernel

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight
