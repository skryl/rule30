import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortPrismGroup

/-!
Execution of the programmed delay, including every low discarded along the way.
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

variable {i j : Nat} {x : Row} {M : Machine}

theorem throughGroups (a : 882≤M.d) (s : Supported M) (f : Dwell.ready x M i)
    (l : ¬M.done j) (h : Fin 19) :
    Leg x M.d (bias M.d i) (.gate h) (Dwell.hit M.d i j)
      .back (Dwell.place M.d i j (Dwell.delay M j) (Dwell.key M j+1)) := by
  obtain ⟨z,b,_⟩ := Dwell.waitBounds s l
  have u (r : Nat) (t : 0<r) (y : r≤Dwell.delay M j) :
      Leg x M.d (bias M.d i) (.gate h) (Dwell.hit M.d i j)
        (.wait 1) (Dwell.place M.d i j r 1) := by
    induction r with
    | zero => omega
    | succ r ih =>
      by_cases g : r=0
      · subst r;exact beginWait a f l h
      apply (ih (by omega) (by omega)).follow
      apply nextGroup a
      intro k p q
      rw [←Bool.not_eq_true,Beacon.illuminated f j (by omega) (by omega) q]
      omega
  apply (u _ z (Nat.le_refl _)).follow
  obtain ⟨r,p⟩ := Dwell.bounds (s.2.2 j l).1
  apply beginBack a (by omega) p
  · intro k t y
    rw [←Bool.not_eq_true,Beacon.illuminated f j z b (by omega)]
    omega
  exact (Beacon.illuminated f j z b p).mpr ⟨l,rfl,rfl⟩

end Escort.Prism

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
