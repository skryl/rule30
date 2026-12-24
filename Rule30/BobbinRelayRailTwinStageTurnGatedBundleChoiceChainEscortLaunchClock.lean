import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortLaunchContact

/-!
The clock has one physical trigger. It turns at the first low, then repeats a fixed return displacement.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Escort
open Two.Residue (Machine)
open Balanced (Room bank scale beat linePort bounded payment Active)
open Flow.Paths (Point tap localStep)
open Junction (repeatable invoice)
open Spine (Growing)

namespace Launch

variable {M : Machine} {x : Row} {G d i k n : Nat} {p : Point}

def follow (G d k : Nat) : Point := check G d k
def back (G : Nat) := Flow.Paths.join (0,8702) (Spine.beam G 1)

theorem forward (G d k : Nat) :
    follow G d 0=(0,0) ∧ follow G d (k+1)=Flow.Paths.join (follow G d k) (clockStep G d) := by
  constructor
  · simp [follow,check,beat,Tag.Return.Needle.stamp]
  rw [follow,follow,clockStep,check,check,Balanced.sum,Nat.mul_succ,Nat.mul_succ]

theorem atTurn (v : 2≤G) (l : 2≤d) (k : Nat) :
    Flow.Paths.join (firstStep G d) (follow G d k)=checkAt G d (k+1) := by
  have t := margin (i:=1) v l (by decide)
  rw [check,Nat.mul_one,Nat.mul_one] at t
  change 8702≤(clockStep G d).2 at t
  have e : check G d (k+1)=Flow.Paths.join (follow G d k) (clockStep G d) := (forward G d k).2
  rw [firstStep,checkAt,e]
  apply Prod.ext <;> dsimp only [Flow.Paths.join] <;> omega

theorem turnedAt (h : Room M G) (v : 2≤G) (l : 2≤M.d) (f : Live x M G i) :
    Turn (Flow.Relay.move x (firstStep G M.d)) (clockStep G M.d) p ↔
      follow G M.d (i-1)=p := by
  have u : 0<i := by have := f.1;unfold horizon at *;omega
  have e {k : Nat} :
      Charged.First (fun j => tap (Flow.Relay.move x (firstStep G M.d)) (follow G M.d j)) k ↔
        k=i-1 := by
    refine Charged.earliest ?_
    intro j a
    rw [Balanced.absolute,atTurn v l,reads h v l f (by omega) (by omega)]
    apply Bool.eq_iff_iff.mpr
    rw [bne_iff_ne,bne_iff_ne]
    omega
  rw [turned (follow G M.d) (forward G M.d 0).1 (fun j => (forward G M.d j).2)]
  simp only [e,exists_eq_left]

def Clock (x : Row) (G d : Nat) (p : Point) :=
  ∃e,Turn (Flow.Relay.move x (firstStep G d)) (clockStep G d) e ∧
    Ray (Flow.Paths.join (Flow.Paths.join (firstStep G d) e) (back G)) (Spine.beam G 1) p

theorem clockPath (h : Room M G) (v : 2≤G) (l : 2≤M.d) (f : Live x M G i) :
    Clock x G M.d p ↔ ∃j,guide G M.d i (j+1)=p := by
  have u : 0<i := by have := f.1;unfold horizon at *;omega
  have y : Flow.Paths.join (checkAt G M.d i) (0,8702)=check G M.d i :=
    Prod.ext (Nat.add_zero _) (Nat.sub_add_cancel (margin v l u))
  simp only [Clock,turnedAt h v l f,exists_eq_left']
  rw [atTurn v l,Nat.sub_add_cancel u,back,←Balanced.associating,y]
  refine along (fun j => guide G M.d i (j+1)) rfl ?_
  intro j
  dsimp only [guide]
  rw [Balanced.associating]
  exact congrArg (Flow.Paths.join _) (Spine.add G _ _).symm

end Launch

end Escort

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
