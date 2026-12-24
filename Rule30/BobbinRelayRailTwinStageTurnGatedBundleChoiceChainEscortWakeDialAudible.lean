import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortWakeDialScan

/-!
An arbitrarily long block of pulse highs followed by a low rules out every proposed comoving period divisible by fifteen. A bounded search finds a single raw bit toggling at each such interval.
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

namespace Dial

variable {M : Machine} {x : Row} {G i n : Nat}

def left (G n : Nat) : Int := 408-↑(length G n)
def right (i : Nat) : Int := ↑(12186+2932*Flow.length i:Nat)

theorem signal (h : Room M G) (f : Active x M G i) (l : 0<n) :
    ∃t,Different x (15*n) t (left G n) := by
  let k := Tandem.cycle G*n+i
  have y : n≤scale G*n :=
    Nat.le_mul_of_pos_left _ (show 0<scale G by have := Balanced.positive h;unfold scale;omega)
  have a : Tandem.cost G*n+n≤k := by unfold k Tandem.cycle;rw [Nat.add_mul];omega
  have u : tap x (Tandem.point G n k)=false := by
    rw [Tandem.threshold h f (by omega) (Nat.le_refl _),show Tandem.cycle G*n+i=k from rfl]
    simp
  have v : tap x (Tandem.point G n (k-n))=true := by
    rw [Tandem.threshold h f (by omega) (by change _≤k;omega),
      show Tandem.cycle G*n+i=k from rfl,bne_iff_ne]
    omega
  refine ⟨15*(k-n),?_⟩
  dsimp only [tap,Tandem.point] at u v
  rw [Different,ray,ray,←Nat.mul_add,Nat.sub_add_cancel (show n≤k by omega),
    show left G n+↑(15*k:Nat)=↑(15*k:Nat)+408-↑(181116*G*n:Nat) by
      unfold left length;omega,
    show left G n+↑(15*(k-n):Nat)=↑(15*(k-n):Nat)+408-↑(181116*G*n:Nat) by
      unfold left length;omega,u,v]
  decide

def site (x : Row) (G i n : Nat) :=
  seek x (15*n) (right i) (right i-left G n).toNat

theorem located (h : Room M G) (f : Active x M G i) (e : ∀z>right i,x z=false) (l : 0<n) :
    let z := site x G i n
    left G n≤z ∧ z≤right i ∧ Rightmost x (15*n) 0 z := by
  obtain ⟨t,w⟩ := signal h f l
  obtain ⟨a,b,y⟩ := prior w
  have v : ∀z>right i,ray x z (0+15*n)=ray x z 0 := by
    intro z q
    rw [blank e _ _ q,blank e _ _ q]
  obtain ⟨u,o,j⟩ := found (n:=(right i-left G n).toNat) v (by omega) y
  have r : a≤right i := Int.le_of_not_gt (fun z => y (v _ z))
  exact ⟨by unfold site;omega,o,j⟩

end Dial

end Escort.Wake

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
