import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortLocal

/-!
The two turn-and-ray paths need interact only at the unique simultaneous return.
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

variable {M : Machine} {x : Row} {p : Point} {G d i : Nat}

theorem dataPath : Data x G d p ↔
    ∃ k a z w t,
      let c := Spine.offset d z w
      Spine.scans x G d k a z w ∧ 0<c ∧ chase G d a c k t=p := by
  constructor
  · rintro ⟨e,u,a,z,w,y,b,v⟩
    obtain ⟨k,h,t⟩ := dataTurn.mp u
    subst e
    let c := Spine.offset d z w
    obtain ⟨t,r⟩ := (along (chase G d a c k) (cadence G d a c k 0).1
      (fun n => (cadence G d a c k n).2.1)).mp v
    exact ⟨k,a,z,w,t,branch.mpr ⟨h,y⟩,b,r⟩
  rintro ⟨k,a,z,w,t,h,b,r⟩
  obtain ⟨u,v⟩ := branch.mp h
  let c := Spine.offset d z w
  have r₁ := (along (chase G d a c k) (cadence G d a c k 0).1
    (fun n => (cadence G d a c k n).2.1)).mpr ⟨t,r⟩
  have y := v.2.2.2.1
  exact ⟨_,dataTurn.mpr ⟨k,u,rfl⟩,⟨a,v.2.1⟩,⟨z,by omega⟩,⟨w,v.2.2.2.2.2.1⟩,v,b,r₁⟩

theorem paired : Data x G d p ∧ Clock x G d p ↔ route x G d p := by
  rw [dataPath,clockPath]
  constructor
  · rintro ⟨⟨k,a,z,w,t,h,b,e⟩,⟨j,m,r,y⟩⟩
    exact ⟨k,a,z,w,j,t,m,h,b,r,e,y⟩
  rintro ⟨k,a,z,w,j,t,m,h,b,r,e,y⟩
  exact ⟨⟨k,a,z,w,t,h,b,e⟩,⟨j,m,r,y⟩⟩

theorem position (h : Room M G) (g : Growing M) (v : 2≤G) (f : repeatable x M G i) :
    Data x G M.d p ∧ Clock x G M.d p ↔ ¬M.done i ∧ p=next M G i :=
  paired.trans (result h g v f)

inductive Emits (G d : Nat) : Row → Prop
  | finish {x} : Halt x G d → Emits G d x
  | follow {x p} : Data x G d p → Clock x G d p →
      Emits G d (Flow.Relay.move x p) → Emits G d x

theorem follows : Emits G d x ↔ Ends G d x := by
  constructor
  · intro e
    induction e with
    | finish a => exact .hit (haltPath.mp a)
    | follow u v _ ih => exact .later (paired.mp ⟨u,v⟩) ih
  intro e
  induction e with
  | hit a => exact .finish (haltPath.mpr a)
  | later r _ ih => exact .follow (paired.mpr r).1 (paired.mpr r).2 ih

end Escort

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
