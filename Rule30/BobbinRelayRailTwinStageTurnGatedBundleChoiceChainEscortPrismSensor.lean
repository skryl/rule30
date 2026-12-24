import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortPrismPivot

/-!
The second raw sample alone marks the exact return.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Escort.Prism
open Two.Residue (Machine)
open Balanced (scale beat)
open Flow.Paths (Point tap localStep)
open Spine (Growing)
open Beacon (Valid)
open Two.Ray (Table)
open Dwell (Supported ready lane key delay frame hit strike atSlot span beta base charge tape cost frames place distance length origin initialFrame pin)

variable {M : Machine} {x : Row} {i j d k w r t c g : Nat}

theorem raw (a : Trigger.Active x 3 (Dwell.tape M) c)
    (p : 1008000≤r) (h : 2*c≤r)
    (l : 24684*r+c≤t) (b : t≤24686*r+c)
    (e : t+c=24685*r+g)
    (d : g=0 → 24686 ∣ r+2*c) :
    tap x (mirror (Tandem.point 3 r t))=(g != 0) := by
  obtain ⟨y,z,u⟩ := firstLow p h l b e d
  rw [reflect,Trigger.threshold (Dwell.fits M) a y z]
  change (t != 24686*image r t+c)=(g != 0)
  apply Bool.eq_iff_iff.mpr
  simp only [bne_iff_ne,ne_eq,u]

theorem turnSignal (a : Dwell.ready x M i) (p : 12343 ∣ M.d) (w : Nat)
    (h : 0<i) (b : 21*i≤j) (v : k≤Dwell.distance M.d j w) :
    tap (turn x (bias M.d i)) (mirror (down (bias M.d i) (Dwell.place M.d i j w k)))=
      (k != Dwell.distance M.d j w) := by
  let r := Dwell.frames M.d i j w k
  let c := bias M.d i
  let t := 24672*r+Dwell.cost M.d i j w k-c
  let g := Dwell.distance M.d j w-k
  have z := reach M.d i j w k
  have u := range M.pos h b
  have e := Dwell.relative M.pos (show i≤j by omega) w k
  have m : 1008000≤r ∧ 2*c≤r := by unfold r c Dwell.frames;omega
  have y : 24684*r+c≤t ∧ t≤24686*r+c ∧ t+c=24685*r+g := by
    unfold t g c r;omega
  have q : g=0 → 24686 ∣ r+2*c := by
    intro a
    have l : k=Dwell.distance M.d j w := by unfold g at a;omega
    unfold r c
    rw [l]
    exact divides M.pos p (by omega) w
  have f : down c (Dwell.place M.d i j w k)=Tandem.point 3 r t := by
    rw [Dwell.place,Beacon.stamp,down,Tandem.point]
    apply Prod.ext <;> dsimp only [t,r,c] <;> omega
  rw [f,raw (current a) m.1 m.2 y.1 y.2.1 y.2.2 q]
  apply Bool.eq_iff_iff.mpr
  simp only [bne_iff_ne]
  unfold g;omega

end Escort.Prism

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
