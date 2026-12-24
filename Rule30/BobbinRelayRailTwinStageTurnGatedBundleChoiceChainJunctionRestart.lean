import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainJunctionRoute

/-!
A complete translated later row, with unchanged periodic table and
a fresh scaled front. Both launch modes enter the same recurrent state.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Junction
open Two.Residue (Machine)
open Balanced (Room bank scale beat linePort bounded channels weight payment)
open Flow.Paths (Point tap localStep)

variable {M : Machine} {x : Row} {G A i : Nat} {s : List (Option Nat)} {b : Bool} {p : Point}

theorem advances (h : Room M G) (A i : Nat) : 0<(endpoint M G A i).1 := by
  have m : 0<routeSize M.d i := Nat.lt_of_lt_of_le M.pos (Nat.le_add_right ..)
  have q := Nat.mul_pos (Balanced.positive h) (Nat.mul_pos (show 0<4 by decide) m)
  dsimp only [endpoint,beat,Tag.Return.Needle.stamp]
  omega

theorem restored (h : Room M G) (t : Runs x M G A i) :
    repeatable (Flow.Relay.move x (endpoint M G A i)) M G (M.next i) := by
  obtain ⟨f,n,B,y,j,u,z,rfl,a⟩ := t
  let k := routeSize M.d i
  let r := Balanced.base G k
  obtain ⟨e,f₁,m,v⟩ := a r
    (Nat.mul_le_mul_left (G+G) (Nat.mul_le_mul_left 4 (extent M.pos i).1))
  obtain ⟨g,C,p,q⟩ := Flow.walk z u r
  have zero := e.trans (Balanced.complete h k).1
  have same : Flow.after u r=bank M G := by
    rw [v]
    dsimp only [r,k]
    rw [(extent M.pos i).2,Balanced.repeats h]
  have x₁ : Flow.elapsed u r=30840*(G*(4*k)) := by
    rw [(Tag.Return.motion ..).1,m,←(Tag.Return.motion ..).1]
    exact (Balanced.span h k).1
  have x₂ : Flow.distance u r=45279*(G*(4*k)) := by
    rw [(Tag.Return.motion ..).2,m,←(Tag.Return.motion ..).2]
    exact (Balanced.span h k).2
  rw [zero] at p
  rw [zero,same] at q
  have payout : spent M G A i+M.d*M.next i=y+Flow.earned u j r := by
    rw [(Balanced.complete h k).2.1] at f₁
    have := funding h A i
    dsimp only [k] at f₁
    omega
  refine ⟨_,_,_,Flow.spending p payout,?_⟩
  change Flow.view (Double.config (Flow.ready f n B j u) n)
    (30840*(G*(4*k))+15*spent M G A i)
    (45279*(G*(4*k)))=Double.config (Flow.ready g (n+Flow.distance u r)
      (C+spent M G A i) 0 (bank M G)) (n+Flow.distance u r)
  rw [Flow.later,←x₁,←x₂,steps_add,q,Flow.delay p payout]

theorem returned (h : Room M G) (g : 2≤G) (f : Live x M G i b) (c : Balanced.cables M G s)
    (a : route x G M.d s b p) :
    0<p.1 ∧ Live (Flow.Relay.move x p) M G (M.next i) false := by
  obtain rfl := (result h g f c).mp a
  exact ⟨advances h _ _,restored h (runs h g f)⟩

end Junction

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
