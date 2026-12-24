import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainSpineAtlas

/-! Every candidate has its own first-low scan and continuation on the same physical orbit. Its index in the arithmetic progression is an unbounded quantity. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Spine.Atlas
open RingScan Carry Shadow.Control Counter Growth
open Two.Residue (Machine)
open Balanced (Room bank scale beat linePort bounded payment)
open Flow.Paths (Point tap localStep)
open Junction (repeatable invoice)
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

variable {M : Machine} {x : Row} {G i j k : Nat} {p q : Point}

theorem edges (h : Room M G) (g : Growing M) (v : 2≤G) (l : i≤j) :
    route (rowAt M G i) G M.d (point G M.d (j-i)) q ↔
      ¬M.done j ∧ q=point G M.d (M.next j-i) := by
  rw [result h g v (suffix h l)]
  refine and_congr_right fun z => ?_
  have := (rising g z).1
  rw [point,point,add,travel,←Nat.mul_add,show j-i+(M.next j-j)=M.next j-i by omega]

theorem reports (h : Room M G) (v : 2≤G) (l : i≤j) :
    stop (rowAt M G i) G M.d (point G M.d (j-i)) ↔ M.done j :=
  stopped h v (suffix h l)

theorem programs (h : Room M G) (g : Growing M) (v : 2≤G) (l : i≤j) :
    Ends (rowAt M G i) G M.d (point G M.d (j-i)) ↔ Halts M.next M.done j :=
  equivalent h g v (suffix h l)

theorem located (h : Room M G) (i k r : Nat) :
    Junction.trigger (Flow.Relay.move (rowAt M G i) (point G M.d k)) G M.d r ↔ r=i+k :=
  Junction.located h (all h i k).2

theorem goes (h : 0<G) (e : 0<j) (k : Nat) : k≤(point G j k).1 := by
  have u := Nat.le_mul_of_pos_left k e
  have v := Nat.le_mul_of_pos_left (j*k) (Nat.mul_pos (show 0<123360 by decide) h)
  rw [point,beam,formula]
  dsimp only
  omega

theorem onPath (u : Visit (rowAt M G i) G M.d k p) :
    Ends (rowAt M G i) G M.d p → Ends (rowAt M G i) G M.d (0,0) := by
  induction u with
  | first => intro t; exact t
  | next _ t ih => intro z; exact ih (.later t z)

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Spine.Atlas
