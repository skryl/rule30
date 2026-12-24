import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortMateFieldTrace

/-! Coincidence, restart and terminal observations on a passive field.
The comparison observer starts at the same point and uses only that field. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Escort.Mate.Field
open Two.Residue (Machine)
open Balanced (beat)
open Flow.Paths (Point tap)
open Dwell (Supported)
set_option Elab.async false
set_option maxRecDepth 8000
set_option maxHeartbeats 3000000

inductive Encounter (M : Machine) (a : Nat) : Nat → Point → Prop
  | first : Encounter M a 0 Dwell.pin
  | next {k p q} : Encounter M a k p → read M a p=false →
      meet M a p q → Encounter M a (k+1) q

def report (M : Machine) (a : Nat) :=
  ∃ k p, Encounter M a k p ∧ read M a p=true

variable {x : Row} {M : Machine} {i k : Nat} {p : Point}

theorem sameVisits (f : Port x M i) (g : Supported M) (e : i%M.d=0) :
    Visit x M.d k p ↔ Encounter M (load M.d*i) k p := by
  constructor
  · intro h
    induction h with
    | first => exact .first
    | next v b z ih =>
      rw [visitBit f g e v] at b
      exact .next ih b ((meetingEq f g e v _).mp z)
  · intro h
    induction h with
    | first => exact .first
    | next _ b z ih =>
      rw [←visitBit f g e ih] at b
      exact .next ih b ((meetingEq f g e ih _).mpr z)

theorem sameEvent (f : Port x M i) (g : Supported M) (e : i%M.d=0) :
    event x M.d ↔ report M (load M.d*i) := by
  constructor
  · rintro ⟨k,p,v,b⟩
    rw [visitBit f g e v] at b
    exact ⟨k,p,(sameVisits f g e).mp v,b⟩
  rintro ⟨k,p,v,b⟩
  have w := (sameVisits f g e).mpr v
  rw [←visitBit f g e w] at b
  exact ⟨k,p,w,b⟩

theorem program (z : Nat) :
    detect (install z) ↔ report Launch.program (load Launch.program.d*Launch.input z) :=
  sameEvent (start z) supported (Launch.aligned Launch.width
    (Two.Quotient.layout Rule30.DoubleRelay.Bobbin.Universal.alphabet
      Rule30.DoubleRelay.Bobbin.Universal.interpreter).length z)

theorem detector (p : Two.CM.Table) (s : Two.CM.State) :
    report Launch.program (load Launch.program.d*Launch.input (Charged.instanceCode p s)) ↔
      Two.CM.Terminates p s :=
  (program _).symm.trans (Mate.detector p s)

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Escort.Mate.Field
