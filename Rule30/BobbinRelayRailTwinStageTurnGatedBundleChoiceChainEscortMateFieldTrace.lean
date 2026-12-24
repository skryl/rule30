import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortMateFieldStep
import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortMateFieldMeeting

/-! Every position, mode and observation following every visit is identical
on the two fields. No new motion or instruction table is used here. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Escort.Mate.Field
open Two.Residue (Machine)
open Balanced (beat)
open Flow.Paths (Point tap)
open Dwell (Supported)
set_option Elab.async false
set_option maxRecDepth 8000
set_option maxHeartbeats 3000000

variable {i k : Nat} {x : Row} {M : Machine} {p q : Point}

def advance (M : Machine) (a : Nat) (s : Bool) (u : State) : State :=
  let v := table M.d s (sample M a u) u.mode
  ⟨v.1,Flow.Paths.join u.pos v.2⟩

def launch (p : Point) : State := ⟨.scan,Flow.Paths.join p leave⟩

theorem gate (l : Locale x M i p) : Area M.d i (launch p) := by
  obtain ⟨r,b,j,rfl,h,_⟩ := l
  refine ⟨r,b,j,?_,h⟩
  exact (Balanced.associating _ _ _).trans (congrArg (Flow.Paths.join _) depart.1)

theorem travels (f : Port x M i) (e : i%M.d=0) (s : Bool)
    (u : State) (h : Area M.d i u) (n : Nat) :
    let y := iterateSource (step x M.d s) u n
    let z := iterateSource (advance M (load M.d*i) s) u n
    y=z ∧ sense x y=sample M (load M.d*i) z := by
  induction n generalizing u with
  | zero => exact ⟨rfl,equal f e u h⟩
  | succ n ih =>
    have b : step x M.d s u=advance M (load M.d*i) s u := by
      simp only [step,advance,equal f e u h]
    dsimp only [iterateSource]
    rw [←b]
    exact ih _ (progress f u h s)

def pulseAt (M : Machine) (a : Nat) (s : Bool) (p q : Point) : Prop :=
  ∃ n i, iterateSource (advance M a s) (launch p) n=⟨.send i,q⟩

def meet (M : Machine) (a : Nat) (p q : Point) :=
  pulseAt M a false p q ∧ pulseAt M a true p q

theorem pulses (f : Port x M i) (g : Supported M) (e : i%M.d=0) (v : Visit x M.d k p)
    (s : Bool) (q : Point) :
    hearAt x M.d s p q ↔ pulseAt M (load M.d*i) s p q := by
  rw [hearAt,itinerary,pulseAt]
  apply exists_congr
  intro n
  have t := (travels f e s _ (gate (reach f g v)) n).1
  rw [←t];rfl

theorem meetingEq (f : Port x M i) (g : Supported M) (e : i%M.d=0)
    (v : Visit x M.d k p) (q : Point) :
    touch x M.d p q ↔ meet M (load M.d*i) p q :=
  and_congr (pulses f g e v false q) (pulses f g e v true q)

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Escort.Mate.Field
