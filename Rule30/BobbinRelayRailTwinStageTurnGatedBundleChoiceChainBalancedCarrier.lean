import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainBalancedBeacon

/-!
Carry the collision result into a second meeting and prove that
a bounded shift absorbs the full payment offset.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Balanced
open Two.Residue (Machine)

open Flow.Paths (Point localStep)

variable {G d a k n t m : Nat}

def signal (G d : Nat) (u : Point) (t : Nat) :=
  Flow.Paths.join u (beat G (d*t) ((fare G d-d)*t))

def rack (G d a k n : Nat) :=
  Flow.Paths.join (prize G d a k 0) (beat G (d*n) (fare G d*n))

theorem starts (G d a k : Nat) (u : Point) :
    signal G d u 0=u ∧
    rack G d a k 0=Flow.Paths.join (marker G d a k) (16+15*d,15) ∧
    main G d k 0=beacon G d k := by
  dsimp only [signal,rack,main,prize,delta,marker,lead,beat,Tag.Return.Needle.stamp,Flow.Paths.join]
  simp only [Nat.mul_zero,Nat.add_zero]
  refine ⟨trivial,?_,trivial⟩
  apply Prod.ext <;> dsimp <;> omega

theorem stepsFrom (G d z t : Nat) (u : Point) :
    Flow.Paths.join u (beat G (d*(t+1)) (z*(t+1))) =
    Flow.Paths.join (Flow.Paths.join u (beat G (d*t) (z*t))) (beat G d z) := by
  rw [Nat.mul_succ,Nat.mul_succ,←sum]
  simp only [Flow.Paths.join,Nat.add_assoc]

theorem onward (G d a k t : Nat) (u : Point) :
    signal G d u (t+1)=Flow.Paths.join (signal G d u t) (beat G d (fare G d-d)) ∧
    rack G d a k (t+1)=Flow.Paths.join (rack G d a k t) (beat G d (fare G d)) ∧
    main G d k (t+1)=Flow.Paths.join (main G d k t) (beat G d (fare G d)) :=
  ⟨stepsFrom ..,stepsFrom ..,stepsFrom ..⟩

theorem met (g : 0<G) (p : 0<d) :
    signal G d (prize G d a k n) t=rack G d a k m ↔ n=m ∧ n=t := by
  have y : (fare G d-d)*t + d*t=fare G d*t := by
    rw [←Nat.add_mul,Nat.sub_add_cancel (enough g p).1]
  rw [signal,rack,prize,prize,Charged.Dual.shift _ (delta G d),
    Charged.Dual.shift _ (delta G d),Charged.Dual.identical,sum,sum,same g,Nat.mul_zero]
  constructor
  · rintro ⟨u,v⟩
    have h : t=m := Nat.eq_of_mul_eq_mul_left p (Nat.add_left_cancel u)
    subst m
    have l : n=t := Nat.eq_of_mul_eq_mul_left p (by omega)
    exact ⟨l,l⟩
  rintro ⟨rfl,rfl⟩
  omega

def trim (G d : Nat) :=
  Flow.Paths.join (45720*G-15676,67075*G-22931) (beat G (d-1) (scale G*(d-1)))

theorem localTrim (g : 0<G) (d : Nat) : localStep (trim G d) := by
  refine Charged.Dual.merge ?_ (localBeat ..)
  dsimp only [localStep];omega

theorem removes (p : 0<d) (l : d≤G) :
    Flow.Paths.join (delta G d) (trim G d)=dock G d := by
  let v : Point := (45720*G-15676,67075*G-22931)
  have b : Flow.Paths.join (delta G d) v=beat G 1 (scale G) := by
    dsimp only [delta,origin,delay,v,beat,scale,offset,Tag.Return.Needle.entry,
      Tag.Return.Needle.stamp,Tag.Return.Needle.slab,Flow.Paths.join]
    apply Prod.ext <;> dsimp <;> omega
  have u : Flow.Paths.join (beat G 1 (scale G)) (beat G (d-1) (scale G*(d-1)))=dock G d := by
    rw [sum,dock,Nat.mul_sub, Nat.mul_one]
    have h : scale G≤scale G*d := Nat.le_mul_of_pos_right _ p
    congr 1 <;> omega
  rw [←u,←b]
  simp only [trim,v,Flow.Paths.join,Nat.add_assoc]

end Balanced

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
