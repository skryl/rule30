import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortTriggerEffect

/-!
Only the clock adapts during long-distance motion. It follows a fixed stride to the first low and then emits at another fixed stride.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Escort.Trigger
open Two.Residue (Machine)
open Balanced (scale beat)
open Flow.Paths (Point tap localStep)
open Spine (Growing)

variable {M : Machine} {x : Row} {G d i k n : Nat} {p : Point}

theorem atTurn (v : 2≤G) (l : 2≤d) (k : Nat) :
    Flow.Paths.join (firstStep G d) (Launch.follow G d k)=checkAt G d (k+1) := by
  have t := margin (i:=1) v l (by decide)
  rw [Launch.check,Nat.mul_one,Nat.mul_one] at t
  change 23614≤(Launch.clockStep G d).2 at t
  have e : Launch.check G d (k+1)=Flow.Paths.join (Launch.follow G d k) (Launch.clockStep G d) := (Launch.forward G d k).2
  rw [firstStep,checkAt,e]
  apply Prod.ext <;> dsimp only [Flow.Paths.join] <;> omega

theorem turnedAt (h : Supports M) (l : 2≤M.d) (f : Live x M i) :
    Turn (Flow.Relay.move x (firstStep (width M.d) M.d)) (Launch.clockStep (width M.d) M.d) p ↔
      Launch.follow (width M.d) M.d (i-1)=p := by
  have u : 0<i := positive f
  have e {k : Nat} :
      Charged.First (fun j => tap (Flow.Relay.move x (firstStep (width M.d) M.d)) (Launch.follow (width M.d) M.d j)) k ↔
        k=i-1 := by
    refine Charged.earliest ?_
    intro j a
    rw [Balanced.absolute,atTurn (wide _) l,reads h l f (by omega) (by omega)]
    apply Bool.eq_iff_iff.mpr
    rw [bne_iff_ne,bne_iff_ne]
    omega
  rw [turned (Launch.follow (width M.d) M.d) (Launch.forward (width M.d) M.d 0).1 (fun j => (Launch.forward (width M.d) M.d j).2)]
  simp only [e,exists_eq_left]

def Clock (x : Row) (G d : Nat) (p : Point) :=
  ∃e,Turn (Flow.Relay.move x (firstStep G d)) (Launch.clockStep G d) e ∧
    Ray (Flow.Paths.join (Flow.Paths.join (firstStep G d) e) (back G)) (Spine.beam G 1) p

theorem clockPath (h : Supports M) (l : 2≤M.d) (f : Live x M i) :
    Clock x (width M.d) M.d p ↔ ∃j,Launch.guide (width M.d) M.d i (j+1)=p := by
  have u : 0<i := positive f
  have y : Flow.Paths.join (checkAt (width M.d) M.d i) (0,23614)=Launch.check (width M.d) M.d i :=
    Prod.ext (Nat.add_zero _) (Nat.sub_add_cancel (margin (wide _) l u))
  simp only [Clock,turnedAt h l f,exists_eq_left']
  rw [atTurn (wide _) l,Nat.sub_add_cancel u,back,←Balanced.associating,y]
  refine along (fun j => Launch.guide (width M.d) M.d i (j+1)) rfl ?_
  intro j
  dsimp only [Launch.guide]
  rw [Balanced.associating]
  exact congrArg (Flow.Paths.join _) (Spine.add (width M.d) _ _).symm

theorem outward (v : 2≤G) (d : Nat) :
    localStep (firstStep G d) ∧ localStep (Launch.clockStep G d) ∧
    localStep (back G) ∧ localStep (Spine.beam G 1) := by
  have q : localStep (Launch.clockStep G d) := Balanced.localBeat ..
  refine ⟨?_,q,?_,Balanced.localBeat ..⟩
  · dsimp only [localStep,firstStep] at *
    omega
  rw [back,Spine.beam,Spine.formula]
  dsimp only [localStep,Flow.Paths.join]
  omega

end Escort.Trigger

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
