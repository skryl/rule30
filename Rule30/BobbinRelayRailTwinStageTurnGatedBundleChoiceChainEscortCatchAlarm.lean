import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortCatchLive

/-!
One synchronous cell read at each actual meeting replaces a separate terminal scan. The external meeting process is still required.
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

namespace Catch
open Flow.Paths (join)

variable {M : Machine} {G i : Nat} {x : Row}

/-- On the initial cell or an actual meeting, the literal high stops both probes.
A low sends them away for the next round. No deadline or visit counter occurs here. -/
inductive Alarm (G d : Nat) : Row → Prop
  | high {x} : x 408=true → Alarm G d x
  | low {x p} : x 408=false → Data x G d p → Clock x G d p →
      Alarm G d (Flow.Relay.move x p) → Alarm G d x

theorem equivalent (h : Room M G) (g : Growing M) (s : Halves M) (v : 2≤G)
    (f : Live x M G i) :
    Alarm G M.d x ↔ Halts M.next M.done i := by
  constructor
  · intro q
    induction q generalizing i with
    | high e => exact ⟨0,(terminal f).mp e⟩
    | low l u w _ ih =>
      obtain ⟨n,e⟩ := ih (resumed h g s v f l u w).2
      exact ⟨n+1,e⟩
  rintro ⟨n,e⟩
  induction n generalizing x i with
  | zero => exact .high ((terminal f).mpr e)
  | succ n ih =>
    cases l : x 408 with
    | true => exact .high l
    | false =>
      obtain ⟨u,w⟩ := (meeting (p:=next M G i) h g s v f l).mpr rfl
      exact .low l u w (ih (resumed h g s v f l u w).2 e)

theorem origin {m : Nat} (u : Two.Ray.Table m) (q : Two.Ray.State m) :
    0<Wake.Dial.Signal.loaded u 13 q := by
  have h : 0<Two.Prime.pack q.x q.y :=
    Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  have y : 0<Spine.value 13 q.x q.y := by unfold Spine.value;omega
  have t := Nat.mul_pos (Nat.succ_pos (Wake.Dial.Signal.pad m)) y
  rw [Wake.Dial.Signal.loaded,Spine.encode,Two.Residue.write,Wake.Dial.Signal.pairedState]
  exact Nat.lt_of_lt_of_le t (Nat.le_add_left _ _)

end Catch

end Escort

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
