import Rule30.BobbinRelayRailTwinStageTurnGatedParitySweepMarkMachine

/-!
Exact equality to a fixed query using an additive bias on the initial front.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Sweep.Mark
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

/-- The queried value only changes the initial front by a translation.
No subtraction by the unknown rear payment enters that translation. -/
def query (n i j a : Nat) (c : Bool) := seedAt (n+1) (i+(2^n-a)) j n c

theorem shifted {k a d : Nat} (g : k<d) (u : a<d) :
    (k+(d-a))%d=0 ↔ k=a := by
  by_cases s : k<a
  · rw [Nat.mod_eq_of_lt (by omega : k+(d-a)<d)]
    omega
  rw [Nat.mod_eq_sub_mod (by omega : d≤k+(d-a)),
      Nat.mod_eq_of_lt (by omega : k+(d-a)-d<d)]
  omega

theorem equal {n i j a : Nat} (f : i<2^n) (g : j<2^n)
    (h : Rear.cost j≤i) (l : a<2^n) (c : Bool) :
    ∃t,Output (query n i j a c) t (j != 0) c (decide (i-Rear.cost j=a)) := by
  have d : i+(2^n-a)<2^(n+1) := by rw [Nat.pow_succ];omega
  have e : j<2^(n+1) := by rw [Nat.pow_succ];omega
  have y := testMask d e (by omega) (Nat.le_succ n) c
  rw [show i+(2^n-a)-Rear.cost j=i-Rear.cost j+(2^n-a) by omega,
    decide_eq_decide.mpr (shifted (k:=i-Rear.cost j) (by omega) l)] at y
  exact ⟨_,y⟩

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Sweep.Mark
