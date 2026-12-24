import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainChargedDualCollisionShape

/-!
Any moving silhouette with constant tails has a uniform upper bound
on the number of waiting pairs it can match on a visit.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Charged
open Two.Residue

namespace Dual

namespace Collision

open Flow.Paths (Point tap)

variable {M : Machine} {G i d a r k n : Nat} {x : Row} {p : Point}
  {e : Nat → Int} {paint : Int → Bool} {N : Nat}

def arm (p : Point) (G d a r i k : Nat) :=
  Flow.Paths.join p (far (probe G d a r i k))

def shot (p : Point) (G d a r i k : Nat) :=
  Flow.Paths.join p (strike (probe G d a r i k))

theorem positions (p : Point) (G d a r i k : Nat) :
    let u := arm p G d a r i k
    let v := shot p G d a r i k
    let z := arm p G d a r i (k+1)
    (u.2=v.2 ∧ u.1≤v.1) ∧ (0<d → v.2=z.2 ∧ v.1≤z.1) := by
  have t := successive G d a r i k
  dsimp only [arm,shot]
  constructor
  · rw [t.1]
    dsimp only [Flow.Paths.join];omega
  intro h
  rw [t.2 h]
  dsimp only [Flow.Paths.join];omega

def copies (x : Row) (e : Nat → Int) (paint : Int → Bool) (p : Point)
    (G d a r i n : Nat) :=
  ∀k<n,
    let u := arm p G d a r i k
    let v := shot p G d a r i k
    shade e paint u=tap x u ∧ shade e paint v=tap x v

theorem lengthLimit (w : Wall e) (b : Bounded paint N) (h : Room M G)
    (f : Live (Flow.Relay.move x p) M G i)
    (v : copies x e paint p G M.d (line M i).a (i%M.d) i (count M i)) :
    count M i≤N+1 := by
  refine limited w b (arm p G M.d (line M i).a (i%M.d) i)
    (shot p G M.d (line M i).a (i%M.d) i) (fun k => (positions ..).1)
    (fun k => (positions ..).2 M.pos) ?_
  intro k l
  have t := read h f (Nat.le_of_lt l)
  rw [if_neg (by omega),codeAt,absolute,absolute] at t
  rw [(v k l).1,(v k l).2]
  exact ⟨congrArg Prod.fst t,congrArg Prod.snd t⟩

end Collision

end Dual

end Charged

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
