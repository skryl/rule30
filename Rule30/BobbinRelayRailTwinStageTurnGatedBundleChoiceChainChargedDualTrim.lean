import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainChargedDualTwins

/-!
The signed pair meets later than the old single-ray trigger. A bounded
causal shift places the scan marker and the signed release on the same
clock. A second bounded shift restores the existing return geometry.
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

open Flow.Paths (Point localStep)
open Tag.Return.Needle (stamp localStamp)

variable {G d a r k m t n : Nat}

def bridge (G d : Nat) : Point :=
  (30840*G-(786+15*d),45279*G-1120)

def trim (G d r : Nat) :=
  Flow.Paths.join (bridge G d) (Flow.Paths.join (extra (G-lag d r)) (stamp G (skip d r-3) 0))

theorem merge {p q : Point} (h : localStep p) (v : localStep q) :
    localStep (Flow.Paths.join p q) := by
  dsimp only [localStep,Flow.Paths.join] at *;omega

theorem localTrim (l : r<d) (v : 2*d≤G) : localStep (trim G d r) := by
  refine merge ?_ (merge (localExtra _) (localStamp ..))
  dsimp only [localStep,bridge];omega

theorem compensate (l : r<d) (v : 2*d≤G) :
    Flow.Paths.join (post d r) (trim G d r)=
      Flow.Paths.join (extra G) (stamp G (skip d r-2) 0) := by
  have z : lag d r≤G := by rw [lag];omega
  have a : 3≤skip d r := by have := (lead l).1;omega
  have b : G*(skip d r-2)=G*(skip d r-3)+G := by
    rw [←Nat.mul_succ];congr 1;omega
  dsimp only [post,trim,extra,bridge,Flow.Paths.join,stamp]
  rw [b]
  apply Prod.ext <;> dsimp <;> omega

def rack (G d a r k n : Nat) :=
  Flow.Paths.join (ahead G d a r k n) (post d r)

def signal (G d : Nat) (u : Point) (t : Nat) :=
  Flow.Paths.join u (stamp G (4*d*t) ((pitch G d-d)*t))

def lineUp (G d a r k n t : Nat) :=
  Flow.Paths.join (Flow.Paths.join (rack G d a r k n) (trim G d r)) (stamp G 0 t)

theorem shift (p q r : Point) :
    Flow.Paths.join (Flow.Paths.join p q) r=Flow.Paths.join (Flow.Paths.join p r) q := by
  dsimp only [Flow.Paths.join];apply Prod.ext <;> dsimp <;> omega

theorem identical (p q u : Point) : Flow.Paths.join p u=Flow.Paths.join q u ↔ p=q := by
  simp only [Flow.Paths.join,Prod.mk.injEq,Nat.add_right_cancel_iff,Prod.ext_iff]

theorem launch (G d a r k : Nat) :
    rack G d a r k 0=Flow.Paths.join (output G d a r k 0) (post d r) := by
  rw [rack,launchAhead]

theorem rackStep (G d a r k n : Nat) :
    rack G d a r k (n+1)=Flow.Paths.join (rack G d a r k n) (stamp G (4*d) (pitch G d)) := by
  rw [rack,rack,aheadStride,shift]

theorem starts (G d : Nat) (u : Point) : signal G d u 0=u := by
  simp [signal,Flow.Paths.join,stamp]

theorem signalStep (G d : Nat) (u : Point) (t : Nat) :
    signal G d u (t+1)=Flow.Paths.join (signal G d u t) (stamp G (4*d) (pitch G d-d)) := by
  rw [signal,signal,Nat.mul_succ,Nat.mul_succ,←Tag.Return.Needle.sum]
  dsimp only [Flow.Paths.join]
  apply Prod.ext <;> dsimp <;> omega

theorem meet (g : 0<G) (p : 0<d) :
    signal G d (Flow.Paths.join (output G d a r k n) (post d r)) t=rack G d a r k m ↔
      n=m ∧ n=t := by
  rw [signal,shift,rack,identical]
  exact passed g p

theorem fixed (l : r<d) (v : 2*d≤G) (a k n t : Nat) :
    lineUp G d a r k n t=follower G d a r k n t := by
  have b := compensate l v
  dsimp only [lineUp,rack,follower,Flow.Paths.join] at b ⊢
  have y := congrArg Prod.fst b
  have z := congrArg Prod.snd b
  dsimp only at y z
  apply Prod.ext <;> dsimp <;> omega

end Dual

end Charged

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
