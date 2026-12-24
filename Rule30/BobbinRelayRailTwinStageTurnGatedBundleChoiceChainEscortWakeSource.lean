import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortWakeVisit

/-!
Stationary readout on every consecutive pair of genuine visits and on every alternative candidate. Physical access to the numbers leaves the problem of marking the genuine windows.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Escort.Wake
open Two.Residue (Machine)
open Balanced (Room bank scale beat linePort bounded payment Active)
open Flow.Paths (Point tap localStep)
open Junction (repeatable invoice)
open Spine (Growing)

variable {M : Machine} {x : Row} {G i k n N : Nat} {p q b c : Point}

def value (x : Row) (G d N t u : Nat) :=
  count G d N (station x t) (station x u)

theorem source (h : Room M G) (g : Growing M) (v : 2≤G)
    (f : repeatable x M G i) (r : Visit x G M.d k p) (s : Visit x G M.d (k+1) q)
    (y : knocks x G M.d p b) (z : knocks x G M.d q c) (l : c.1≤N) :
    value x G M.d N b.1 c.1=iterateSource M.next i (k+1) := by
  obtain rfl := ((only h g v f r).mp y).symm
  obtain rfl := ((only h g v f s).mp z).symm
  have a := valid h g v f r
  exact across h a.2 a.1 (consecutive h g v f r s) l

/-- The same readout works for every competitor. It reports the number represented
there, independently of the separate condition that makes a visit genuine. -/
theorem option (h : Room M G) (g : Growing M) (v : 2≤G)
    (f : repeatable x M G i) (r : Visit x G M.d k p)
    (y : knocks x G M.d p b)
    (w : q=Flow.Paths.join p (guide G M.d (iterateSource M.next i k) (M.d*n)))
    (z : knocks x G M.d q c) (l : c.1≤N) :
    value x G M.d N b.1 c.1=n := by
  obtain rfl := ((only h g v f r).mp y).symm
  have e : repeatable (Flow.Relay.move x q) M G n := by
    rw [w,←Flow.Relay.joined]
    exact after h v (history h g v f r).1 _
  obtain ⟨t,d,a⟩ := z
  obtain ⟨j,t₁,rfl⟩ := clockTurn.mp d
  rw [(ready h e).mp t₁] at a
  have u := valid h g v f r
  apply across h u.2 u.1 _ l
  rw [←a,w]
  exact rings v _ _ _ _

/-- Testing the decoded successor identifies the clock pulse at which the data
probe co-locates. This implication assumes observation at the next genuine turn. -/
theorem agree (h : Room M G) (g : Growing M) (v : 2≤G)
    (f : repeatable x M G i) (r : Visit x G M.d k p) (s : Visit x G M.d (k+1) q)
    (y : knocks x G M.d p b) (z : knocks x G M.d q c) (l : c.1≤N) :
    Data (Flow.Relay.move x p) G M.d
      (guide G M.d (iterateSource M.next i k) (M.d*n)) ↔
    value x G M.d N b.1 c.1=n := by
  rw [source h g v f r s y z l,Spine.extend]
  have u := (history h g v f r).1
  have t := (candidates h v u n).1
  cases s with
  | next a e m =>
    obtain rfl := unique h g v f r a
    have y := (position h g v u).mp ⟨e,m⟩
    constructor
    · intro w
      have a := ((position h g v u).mp ⟨w,t⟩).2
      rw [next,(forms G M.d 0 0 _ 0 _).2,(forms G M.d 0 0 _ 0 _).2,Spine.formula,Spine.formula] at a
      have r := (Prod.mk.inj a).2
      have g₁ := Nat.mul_pos (show 0<181116 by decide) (Balanced.positive h)
      exact (Nat.eq_of_mul_eq_mul_left M.pos
        (Nat.add_left_cancel (Nat.eq_of_mul_eq_mul_left g₁ r))).symm
    intro w
    rw [←w]
    exact ((position h g v u).mpr ⟨y.1,rfl⟩).1

end Escort.Wake

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
