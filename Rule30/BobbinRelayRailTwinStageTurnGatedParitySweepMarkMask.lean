import Rule30.BobbinRelayRailTwinStageTurnGatedParitySweepMarkCompare

/-!
A selectable low-digit mask. A full-width comparison is the exact changed-zero test.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Sweep.Mark
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

variable {n i j m a : Nat}

/-- All low a changed bits vanish exactly when the first differing
rank is beyond them. Width zero is permitted. -/
theorem masked (h : Rear.cost j≤i) (l : a≤n)
    (g : Contrast.Digit (m+1) (Sweep.total n i j) (j != 0).toNat) :
    tap (a+1)≤tap (m+1) ↔ (i-Rear.cost j)%2^a=0 := by
  rw [increasing,←Sweep.digits h l]
  constructor
  · intro e
    have v : 2^(a+1) ∣ (2^(m+1) : Nat) := Nat.pow_dvd_pow _ e
    have r := congrArg (fun s => s%2^(a+1)) g.1
    dsimp only at r
    rw [Nat.mod_mod_of_dvd _ v,Nat.mod_mod_of_dvd _ v] at r
    exact r
  intro e
  apply Nat.le_of_not_gt
  intro z
  have v : 2^(m+1+1) ∣ (2^(a+1) : Nat) := Nat.pow_dvd_pow _ z
  have r := congrArg (fun s => s%2^(m+1+1)) e
  dsimp only at r
  rw [Nat.mod_mod_of_dvd _ v,Nat.mod_mod_of_dvd _ v] at r
  exact g.2 r

theorem soon (i j : Nat) (l : a≤n) :
    sight (block (tap (a+1)))<endAt (Sweep.total n i j) := by
  have m : tap (a+1)≤tap (n+1) := monotone (Nat.succ_le_succ l)
  apply Nat.lt_of_le_of_lt _ (early n i j)
  unfold sight block
  omega

def seedAt (n i j a : Nat) (c : Bool) :=
  change (launch n i j c) (tap (a+1))

def Output (x : Row) (t : Nat) (p c z : Bool) :=
  let y := cursor x t
  Head.Front x (-951) t p c ∧
  Return x t y (Head.waitTicks p c) ∧
    ∃w,Reports x t y p w z

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Sweep.Mark
