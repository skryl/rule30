import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortLaunchLocal

/-!
The co-located pin serves as both the stop test and the stationary source of the next instruction. The full active register is preserved.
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

variable {M : Machine} {x : Row} {G i : Nat} {p : Point}

theorem again (h : Room M G) (g : Growing M) (v : 2≤G) (d : 2≤M.d)
    (f : Live x M G i) (l : x 408=false) (a : Data x G M.d p) (b : Clock x G M.d p) :
    0<p.1 ∧ Live (Flow.Relay.move x p) M G (M.next i) := by
  have m : ¬M.done i := fun e => Bool.false_ne_true (l.symm.trans ((test h f).mpr e))
  have y := (Spine.rising g m).1
  obtain rfl := (position h g v d f l).mp ⟨a,b⟩
  refine ⟨?_,Nat.le_trans f.1 (Nat.le_of_lt y),effect v f _⟩
  have k := Nat.mul_pos (Nat.mul_pos (show 0<123360 by decide) (Balanced.positive h))
    (show 0<(M.d-1)*i+M.next i by omega)
  rw [next,path,Spine.formula]
  dsimp only
  omega

inductive Alarm (G d : Nat) : Row → Prop
  | high {x} : x 408=true → Alarm G d x
  | low {x p} : x 408=false → Clock x G d p → Data x G d p →
      Alarm G d (Flow.Relay.move x p) → Alarm G d x

theorem equivalent (h : Room M G) (g : Growing M) (v : 2≤G) (d : 2≤M.d)
    (f : Live x M G i) : Alarm G M.d x ↔ Halts M.next M.done i := by
  constructor
  · intro r
    induction r generalizing i with
    | high y => exact ⟨0,(test h f).mp y⟩
    | low l b a _ ih =>
      obtain ⟨n,e⟩ := ih (again h g v d f l a b).2
      exact ⟨n+1,e⟩
  rintro ⟨n,e⟩
  induction n generalizing x i with
  | zero => exact .high ((test h f).mpr e)
  | succ n ih =>
    cases l : x 408 with
    | true => exact .high l
    | false =>
      obtain ⟨a,b⟩ := (position (p:=next M G i) h g v d f l).mpr rfl
      exact .low l b a (ih (again h g v d f l a b).2 e)

end Launch

end Escort

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
