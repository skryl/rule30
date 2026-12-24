import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortWakeLagGrowth

/-! The window starts at a selected clock low. All admissible extra lengths give the same readout, with a sufficient length strictly shorter than the gap to the next low. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

namespace Chain.Escort.Wake.Lag
open Two.Residue (Machine)
open Balanced (Room Active)

open Flow.Paths (Point)
open Junction (repeatable)
variable {M : Machine} {x : Row} {G d i k N : Nat} {p q b : Point}

def budget (G d j : Nat) := 2*(pitch G d*j)

theorem fraction (h : Room M G) (j : Nat) :
    200*budget G M.d j≤duration G M.d*j := by
  have r := Nat.mul_le_mul_right j (Nat.le_of_lt (rates h).2.2)
  rw [budget,←Nat.mul_assoc 200,←Nat.mul_assoc 400]
  exact r

theorem space (h : Room M G) (j n : Nat) (l : j<n) :
    budget G M.d j+length G M.d < duration G M.d*(3*n) := by
  obtain ⟨t,u,w⟩ := stride h
  have p := fraction h j
  have d := Nat.mul_lt_mul_of_pos_left l t
  have e := Nat.mul_le_mul_left (duration G M.d) (show 1≤n by omega)
  rw [Nat.mul_one] at e
  rw [Nat.mul_left_comm _ 3]
  omega

theorem finished (h : Room M G) (g : Flash.Fast M) (v : 2≤G)
    (f : repeatable x M G i) (r : Visit x G M.d k p) (s : Visit x G M.d (k+1) q) :
    (start M G i k p).1+budget G M.d (iterateSource M.next i k)+length G M.d <
      (start M G i (k+1) q).1 := by
  obtain ⟨_,l,e⟩ := times h g v f r s
  rw [e,Nat.add_assoc]
  exact Nat.add_lt_add_left (space h _ _ l) _

theorem recoverAt (h : Room M G) (g : Flash.Fast M) (v : 2≤G)
    (f : repeatable x M G i) (r : Visit x G M.d k p)
    (a : knocks x G M.d p b) (l : budget G M.d (iterateSource M.next i k)≤N) :
    rangeAt G M.d N (clip x b.1)=distance M G i k := by
  rw [←(only h g.1.1 v f r).mp a]
  exact measuredAt h (valid h g.1.1 v f r).2 (placement h g.1.1 v f r)
    (Nat.le_trans (small h g v f r) l)

def seed (G d N : Nat) (a : Tape) := rangeAt G d N a/base G d
def result (G d A B : Nat) (a b : Tape) :=
  (rangeAt G d B b-rangeAt G d A a)/pitch G d

theorem readFirst (h : Room M G) (g : Flash.Fast M) (v : 2≤G)
    (f : repeatable x M G i) (a : knocks x G M.d (0,0) b)
    (l : budget G M.d i≤N) : seed G M.d N (clip x b.1)=i := by
  rw [seed,recoverAt h g v f Visit.first a l,distance,Nat.mul_div_cancel_left _ (rates h).1]

end Chain.Escort.Wake.Lag

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
