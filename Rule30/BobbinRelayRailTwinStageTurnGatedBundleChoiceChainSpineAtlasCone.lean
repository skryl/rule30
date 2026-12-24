import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainSpineAtlasMargin

/-! Uniform late agreement across all installed arguments at every tick in a full stride, including the infinitely many sites farther west. -/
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

variable {r m u : Nat}

theorem cone (a b : Row) (s : Int) (e : ∀z≤s,a z=b z) (u : Nat) (z : Int) (l : z+↑u≤s) :
    Rule30.run a u z=Rule30.run b u z := by
  induction u generalizing z with
  | zero => exact e z (by omega)
  | succ u ih =>
    rw [Rule30.run,Rule30.step,Rule30.run,Rule30.step,
      ih (z-1) (by omega),ih z (by omega),ih (z+1) (by omega)]

theorem half (h : Room M G) (l : settle G M.d r≤k) (v : settle G M.d r≤m)
    (i j : Nat) (z : Int) (b : z≤407+↑(width G M.d (extra G M.d r))) :
    face (rowAt M G i) G M.d k z=face (rowAt M G j) G M.d m z := by
  let s : Int := 407+↑(width G M.d (extra G M.d r))
  have a := (sameStock h l i (s-z).toNat).trans (sameStock h v j (s-z).toNat).symm
  rw [show 407+↑(width G M.d (extra G M.d r))-↑(s-z).toNat=z by unfold s; omega] at a
  exact a

def trace (x : Row) (G d r k u z : Nat) :=
  Rule30.run (face x G d k) u (408+↑r-↑z)

theorem block (h : Room M G) (l : settle G M.d r≤k) (v : settle G M.d r≤m)
    (e : u<duration G M.d) (i j : Nat) :
    trace (rowAt M G i) G M.d r k u=trace (rowAt M G j) G M.d r m u := by
  funext z
  have b := roomAt (Balanced.positive h) M.pos r
  exact cone _ _ _ (half h l v i j) _ _ (by omega)

theorem literal (x : Row) (G d r k u z : Nat) :
    let a := point G d k
    trace x G d r k u z=Rule30.run x (a.1+u) (408+↑r-↑z+↑a.1-↑a.2) :=
  Flow.resumed x _ _ _ _

theorem clock (G d k : Nat) : (point G d k).1=duration G d*k ∧
    (point G d k).2=width G d 1*k := by
  rw [place]
  dsimp only [duration,cost,width]
  simp [Nat.mul_assoc]

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Spine.Atlas
