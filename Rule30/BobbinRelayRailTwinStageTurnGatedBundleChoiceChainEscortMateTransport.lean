import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortMatePulse

/-!
Restart two actual readers at the absolute position of a common pulse. Their definition uses one immutable Rule 30 trajectory.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Escort.Mate
open Two.Residue (Machine)
open Balanced (scale beat)
open Flow.Paths (Point tap localStep)
open Spine (Growing)
open Two.Ray (Table)
open Dwell (Supported)

variable {x : Row} {d : Nat} {s : Bool} {p q : Point}

def place (p : Point) (a : State) : State := ⟨a.mode,Flow.Paths.join p a.pos⟩

theorem measure (x : Row) (p : Point) (a : State) :
    sense x (place p a)=sense (Flow.Relay.move x p) a := by
  obtain ⟨u,q⟩ := a
  cases u <;> simp only [sense,place,GuardRun.raw,Balanced.absolute]

theorem cart (x : Row) (p : Point) (a : State) (d : Nat) (s : Bool) :
    step x d s (place p a)=place p (step (Flow.Relay.move x p) d s a) := by
  rw [step,measure]
  simp only [place,step,Balanced.associating]

theorem travel (x : Row) (p : Point) (a : State) (d : Nat) (s : Bool) (n : Nat) :
    iterateSource (step x d s) (place p a) n=
      place p (iterateSource (step (Flow.Relay.move x p) d s) a n) := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => rw [iterateSource,cart,ih,iterateSource]

def hearAt (x : Row) (d : Nat) (s : Bool) (p q : Point) :=
  Emit x d s ⟨.scan,Flow.Paths.join p leave⟩ q

def touch (x : Row) (d : Nat) (p q : Point) :=
  hearAt x d false p q ∧ hearAt x d true p q

theorem absolute (x : Row) (d : Nat) (s : Bool) (p q : Point) :
    hearAt x d s (Flow.Paths.join p Dwell.pin) q ↔
      ∃r,signal (Flow.Relay.move x p) d s r ∧ Flow.Paths.join p r=q := by
  rw [hearAt,Balanced.associating,depart.1]
  change Emit x d s (place p first) q ↔ _
  simp only [signal,itinerary,travel]
  constructor
  · rintro ⟨n,i,y⟩
    let t := iterateSource (step (Flow.Relay.move x p) d s) first n
    refine ⟨t.pos,⟨n,i,?_⟩,congrArg State.pos y⟩
    have h : t.mode=.send i := congrArg State.mode y
    change t=⟨.send i,t.pos⟩
    rw [←h]
  rintro ⟨z,⟨n,i,y⟩,rfl⟩
  exact ⟨n,i,by rw [y];rfl⟩

end Escort.Mate

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
