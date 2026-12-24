import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortWakeLagBound

/-! Two equal-length strips suffice without supplying their dates or separation. Both can be recorded before the following genuine visit. The terminal strip has no deadline. -/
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
open Two.Ray (Table)

variable {M : Machine} {x : Row} {G d i k n m : Nat} {p q b c : Point}

def fixedRead (G d y : Nat) := result G d (allowance G d y) (allowance G d y)

theorem limits (h : Room M G) (g : Flash.Fast M) (v : 2≤G)
    (f : repeatable x M G i) (r : Visit x G M.d k p) (s : Visit x G M.d (k+1) q)
    (u : knocks x G M.d p b) (w : knocks x G M.d q c) (z : n≤32*iterateSource M.next i (k+1)) :
    b.1+(budget G M.d n+length G M.d)<c.1 := by
  have a := times h g v f r s
  rw [←(only h g.1.1 v f r).mp u,←(only h g.1.1 v f s).mp w,a.2.2]
  exact Nat.add_lt_add_left (fits h z a.1) _

theorem rangeOf (u : Table m) (h : Room (Spine.compile u) G) (v : 2≤G)
    (f : repeatable x (Spine.compile u) G i)
    (s : Visit x G (Spine.compile u).d (k+1) q) :
    let M := Spine.compile u
    let j := iterateSource M.next i k
    let l := iterateSource M.next i (k+1)
    l ≤ cap M.d (j/M.d) ∧ cap M.d (j/M.d) ≤ 32*l := by
  cases s with
  | next t a b =>
    have g := Spine.growing u
    have y := ((position h g v (history h g v f t).1).mp ⟨a,b⟩).1
    dsimp only
    rw [Spine.extend]
    exact extent u y

theorem matched (u : Table m) (h : Room (Spine.compile u) G) (v : 2≤G)
    (f : repeatable x (Spine.compile u) G i)
    (r : Visit x G (Spine.compile u).d k p) (s : Visit x G (Spine.compile u).d (k+1) q)
    (a : knocks x G (Spine.compile u).d p b) (y : knocks x G (Spine.compile u).d q c) :
    let M := Spine.compile u
    let z := iterateSource M.next i k/M.d
    fixedRead G M.d z (clip x b.1) (clip x c.1)=iterateSource M.next i (k+1) ∧
    b.1+(allowance G M.d z+length G M.d)<c.1 ∧
    ∀e l,Visit x G M.d (k+2) e → knocks x G M.d e l →
      c.1+(allowance G M.d z+length G M.d)<l.1 := by
  obtain ⟨l,w⟩ := rangeOf u h v f s
  have g := Flash.scaled u
  have bnd := (times h g v f r s).2.1
  refine ⟨source h g v f r s a y (increasing _ _ (Nat.le_trans (Nat.le_of_lt bnd) l))
    (increasing _ _ l),limits h g v f r s a y w,?_⟩
  intro e l t m
  have z := (times h g v f s t).2.1
  exact limits h g v f s t y m (Nat.le_trans w (Nat.mul_le_mul_left 32 (Nat.le_of_lt z)))

end Chain.Escort.Wake.Lag

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
