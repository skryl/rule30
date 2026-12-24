import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortPrismPulse

/-!
A raw low on the second arm switches the control to the direction reads.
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

variable {M : Machine} {i j w : Nat} {x : Row}

theorem flight (z : 882≤M.d) (p : 12343 ∣ M.d) (a : 0<i) (b : 21*i≤j)
    (s : Supported M) (f : Dwell.ready x M i) (l : ¬M.done j) (h : Fin 19) :
    Leg x M.d (bias M.d i) (.gate h) (Dwell.hit M.d i j)
      .back (Dwell.origin M.d i j (Dwell.delay M j)) := by
  have y (n : Nat) (t : Dwell.key M j+1+n≤Dwell.distance M.d j (Dwell.delay M j)) :
      Leg x M.d (bias M.d i) (.gate h) (Dwell.hit M.d i j)
        .back (Dwell.place M.d i j (Dwell.delay M j) (Dwell.key M j+1+n)) := by
    induction n with
    | zero => exact throughGroups z s f l h
    | succ n ih =>
      apply (ih (by omega)).follow
      apply transfer (m:=strideTo .back) z (a:=true) (b:=false) rfl _ (sameStride ..)
      intro v g
      rw [other x g,turnSignal f p _ a b (by omega),bne_iff_ne.mpr (by omega)]
  have e := (Dwell.long M.pos (show 0<j by omega) (Dwell.delay M j)).1
  have := (Dwell.bounds (s.2.2 j l).1).2
  have v : Dwell.key M j+1≤Dwell.distance M.d j (Dwell.delay M j) := by omega
  have r := y (Dwell.distance M.d j (Dwell.delay M j)-(Dwell.key M j+1)) (by omega)
  rw [Nat.add_sub_of_le v,Dwell.arrival M.pos (by omega)] at r
  exact r

theorem cue (p : 12343 ∣ M.d) (a : 0<i) (b : 21*i≤j) (f : Dwell.ready x M i)
    {s : State} (g : Here (bias M.d i) .back (Dwell.origin M.d i j w) s) :
    sense (turn x (bias M.d i)) s=(false,false) := by
  have v := turnSignal f p w a b (Nat.le_refl _)
  rw [Dwell.arrival M.pos (by omega),bne_self_eq_false] at v
  rw [other x g,v]

theorem receiver (d : Nat) (k : Fin 6) :
    delta (receive d k)=Beacon.receiver d 1 := by
  rw [Beacon.receiver,Flash.wall,Beacon.stamp]
  apply Prod.ext <;>
    dsimp only [delta,receive,Tandem.point,Nat.mul_one] <;> omega

theorem acquired (z : 882≤M.d) (p : 12343 ∣ M.d) (a : 0<i) (b : 21*i≤j)
    (s : Supported M) (f : Dwell.ready x M i) (l : ¬M.done j) (h : Fin 19) :
    Leg x M.d (bias M.d i) (.gate h) (Dwell.hit M.d i j)
      (.hear 1) (Flow.Paths.join (Dwell.origin M.d i j (Dwell.delay M j)) (Beacon.receiver M.d 1)) := by
  apply (flight z p a b s f l h).follow
  apply transfer (m:=receive M.d 1) z (a:=false) (b:=false) rfl (fun _ => cue p a b f)
  rw [receiver]

end Escort.Prism

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
