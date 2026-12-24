import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortPrismEnter

/-!
The two arms start at fixed sites and launch the first group from a live contact.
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

variable {x : Row} {M : Machine} {i j k c : Nat} {p : Point} {h : Fin 19}

theorem atStart (d i : Nat) : Here (bias d i) (.gate 0) (entry d i 0) startState := by
  have z : entry d i 0=pivot (bias d i) := by
    rw [entry,Nat.mul_zero,Nat.mul_zero,Flash.wall,Beacon.stamp]
    simp [Flow.Paths.join,pivot]
  rw [z]
  exact initial _

theorem warm (f : Dwell.ready x M i) (a : k<i) :
    GuardRun.guard x (Flow.Paths.join (entry M.d i k) GuardRun.gate)=(true,true) := by
  have t := tilt M.d
  have u := (Dwell.measures M.pos).2.2.2.1
  have l := Nat.mul_lt_mul_of_pos_left a (show 0<half M.d by omega)
  have b := doubled M.d i
  have e : entry M.d i k=beat 3 (start M.d*k)
      (14*(start M.d*k)+half M.d*k+bias M.d i) := by
    rw [entry,Flash.wall,Beacon.stamp,Beacon.stamp]
    apply Prod.ext <;> dsimp only [Flow.Paths.join,pivot] <;> omega
  unfold bias at *
  rw [e,Dwell.pair f _ (by omega),if_neg (by omega)]

theorem beginning (a : 882≤M.d) (f : Dwell.ready x M i) :
    Path x M.d (bias M.d i) (.gate 0) (entry M.d i 0)
      (.gate 0) (Dwell.hit M.d i (21*i)) := by
  have z (k : Nat) (v : k≤i) : Path x M.d (bias M.d i) (.gate 0) (entry M.d i 0)
      (.gate 0) (entry M.d i k) := by
    induction k with
    | zero => exact .inl ⟨rfl,rfl⟩
    | succ k ih =>
      refine .inr ((ih (by omega)).link ?_)
      exact transfer (m:=boot M.d) a (a:=true) (b:=true) rfl
        (fun _ y => (guards x y).trans (warm f v)) (moves ..)
  rw [←aligned M.pos]
  exact z _ (Nat.le_refl _)

theorem live (f : Dwell.ready x M i) (l : ¬M.done j) :
    GuardRun.guard x (Dwell.strike M.d i j)=(true,false) := by
  rw [Dwell.status f,beq_eq_false_iff_ne.mpr (mt (Trigger.zero M j).mp l)]
  rfl

theorem stopped (f : Dwell.ready x M i) (l : M.done j) :
    GuardRun.guard x (Dwell.strike M.d i j)=(false,true) := by
  rw [Dwell.status f,(Trigger.zero M j).mpr l]
  rfl

theorem beginWait (a : 882≤M.d) (f : Dwell.ready x M i) (l : ¬M.done j) (h : Fin 19) :
    Leg x M.d (bias M.d i) (.gate h) (Dwell.hit M.d i j) (.wait 1) (Dwell.place M.d i j 1 1) :=
  transfer (m:=first M.d) a (a:=true) (b:=false) rfl
    (fun _ y => (guards x y).trans (live f l)) (onset a ..)

end Escort.Prism

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
