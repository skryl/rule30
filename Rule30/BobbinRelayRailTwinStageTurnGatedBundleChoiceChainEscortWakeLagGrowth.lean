import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortWakeLagRate

/-! Bound the cumulative gap in terms of the current argument, irrespective of the number of earlier instructions. -/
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
variable {M : Machine} {x : Row} {G i k j : Nat} {p q : Point}

theorem doubles (g : Flash.Fast M) (l : ¬M.done i) : 2*i < M.next i := by
  obtain ⟨r,t⟩ := Spine.rising g.1.1 l
  have y : 2*M.d≤M.d+1+Spine.span M.d (Charged.line M i).a := by
    have := g.2 i l
    unfold Spine.span;omega
  have b := Nat.mul_le_mul_right i y
  rw [Nat.mul_comm 2 M.d,Nat.mul_assoc M.d 2,Nat.add_mul,Nat.succ_mul M.d] at b
  have a := (g.1.1 i l).2
  apply Nat.lt_of_not_ge
  intro e
  have := Nat.mul_le_mul_left M.d e
  omega

def distance (M : Machine) (G i : Nat) : Nat → Nat
  | 0 => base G M.d*i
  | k+1 => distance M G i k+pitch G M.d*iterateSource M.next i (k+1)

theorem placement (h : Room M G) (g : Spine.Growing M) (v : 2≤G)
    (f : repeatable x M G i) (r : Visit x G M.d k p) :
    Span (start M G i k p) (distance M G i k) := by
  induction r with
  | first => exact before h i
  | @next k p u t a b ih =>
    rw [consecutive h g v f t (Visit.next t a b),distance]
    exact advance ih (jump h _)

theorem small (h : Room M G) (g : Flash.Fast M) (v : 2≤G)
    (f : repeatable x M G i) (r : Visit x G M.d k p) :
    distance M G i k ≤ 2*(pitch G M.d*iterateSource M.next i k) := by
  induction r with
  | first =>
    change base G M.d*i ≤ 2*(pitch G M.d*i)
    have := Nat.mul_le_mul_right i (rates h).2.1
    omega
  | @next k p u t a b ih =>
    let j := iterateSource M.next i k
    have e : 2*j<M.next j :=
      doubles g ((position h g.1.1 v (history h g.1.1 v f t).1).mp ⟨a,b⟩).1
    have z := Nat.mul_le_mul_left (pitch G M.d) (Nat.le_of_lt e)
    rw [Nat.mul_left_comm _ 2] at z
    rw [distance,Spine.extend]
    unfold j at z
    omega

theorem times (h : Room M G) (g : Flash.Fast M) (v : 2≤G)
    (f : repeatable x M G i) (r : Visit x G M.d k p) (s : Visit x G M.d (k+1) q) :
    let j := iterateSource M.next i (k+1)
    0<j ∧ iterateSource M.next i k<j ∧
    (start M G i (k+1) q).1=(start M G i k p).1+duration G M.d*(3*j) := by
  rw [consecutive h g.1.1 v f r s]
  dsimp only [Flow.Paths.join]
  rw [(frame ..).1,Nat.mul_zero,Nat.zero_add]
  have l : iterateSource M.next i k<iterateSource M.next i (k+1) := by
    cases s with
    | next t a b =>
      rw [Spine.extend]
      exact Flash.grows g ((position h g.1.1 v (history h g.1.1 v f t).1).mp ⟨a,b⟩).1
  exact ⟨by omega,l,rfl⟩

end Chain.Escort.Wake.Lag

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
