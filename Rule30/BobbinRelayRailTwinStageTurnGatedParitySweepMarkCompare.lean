import Rule30.BobbinRelayRailTwinStageTurnGatedParitySweepMarkBranch

/-!
A first exact branch for an arbitrary marked width. Acquisition finishes before the primary alert.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Sweep.Mark
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

def block (q : Nat) := (q-123)/5

variable {x : Row} {F q r : Nat} {p : Bool}

theorem compare (h : Base x) (b : Contrast.Live x r)
    (g : Split (cycle r) (cycle p.toNat) q)
    (a : 123≤F) (d : 123≤q) (e : sight (block F)<endAt r) :
    Reports (change x F) (endAt r) (site (endAt r) (Head.front p)) p
      (min (block q) (block F)) (decide (F≤q)) := by
  let i := (F-123)%5
  let j := (q-123)%5
  have l : i<5 := by unfold i;omega
  have v : j<5 := by unfold j;omega
  have u : ray (block F)+i=F := by unfold ray block i;omega
  have w : ray (block q)+j=q := by unfold ray block j;omega
  by_cases k : F≤q
  · have t := blank h b g l e (by omega)
    rw [u] at t
    rw [Nat.min_eq_right (by unfold block;omega),decide_eq_true k]
    exact t
  have s : Split (cycle r) (cycle p.toNat) (ray (block q)+j) := by rw [w];exact g
  have t := paid h b s l e v (by omega)
  rw [u] at t
  rw [Nat.min_eq_left (by unfold block;omega),decide_eq_false k]
  exact t

theorem early (n i j : Nat) :
    sight (block (tap (n+1)))<endAt (Sweep.total n i j) := by
  have l := limit (n+1)
  have u := (dimensions (n+1)).1
  unfold sight block endAt start Sweep.total pulses bias
  omega

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Sweep.Mark
