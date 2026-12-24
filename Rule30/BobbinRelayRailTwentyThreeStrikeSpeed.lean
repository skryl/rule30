import Rule30.BobbinRelayRailTwentyThreeStrikeInput

/-! Bound the fastest effect of an arbitrary disturbance entering a freshly clocked tile. A high at the last protected cell blocks the two-ray advance. Compute a uniform bound for all 46 possible initial phases. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Strike
open RingScan Carry Shadow.Control Counter Fifteen Fifteen.Branch.Pick
open Fifteen.Branch.Pick.Short.Growth Fifteen.Branch.Pick.Short
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

def frontCell (s : Nat) (d : Nat) :=
  (reference (Watch.state false (s%46)) (-↑d)).toNat

def erosion (s : Nat) : Nat → Nat
  | 0 => 0
  | n+1 =>
    let d := erosion s n
    d+(2-frontCell (s+n) d)

theorem nondecreasing (s n : Nat) : erosion s n≤erosion s (n+1) := by
  rw [erosion]
  exact Nat.le_add_right _ _

theorem shorter (s : Nat) {a b : Nat} (l : a≤b) : erosion s a≤erosion s b := by
  induction b with
  | zero => rw [show a=0 by omega];exact Nat.le_refl _
  | succ n h =>
    by_cases e : a=n+1
    · rw [e];exact Nat.le_refl _
    exact Nat.le_trans (h (by omega)) (nondecreasing _ _)

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 18000 in
theorem speed (s : Fin 46) : erosion s.val 246≤366 := by
  revert s;decide +kernel

theorem speedAt (s : Fin 46) (n : Nat) (h : n≤246) : erosion s.val n≤366 :=
  Nat.le_trans (shorter _ h) (speed _)

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Strike
