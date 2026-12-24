import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortMateFieldShift

/-! The observer as a function of an arbitrary field of bits. It uses the exact
Mate decision table for both media. It cannot see the two tracks or their phase. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Escort.Mate.Field
open Two.Residue (Machine)
open Balanced (beat)
open Flow.Paths (Point tap)
open Dwell (Supported)
set_option Elab.async false
set_option maxRecDepth 8000
set_option maxHeartbeats 3000000

abbrev Film := Point → Bool

def senseBit (film : Film) (u : State) : Bool :=
  match u.mode with
  | .scan => !((film u.pos,film (Flow.Paths.join u.pos (0,1))) == (true,true))
  | .send _ => false
  | _ => film u.pos

def move (d : Nat) (film : Film) (s : Bool) (u : State) : State :=
  let v := table d s (senseBit film u) u.mode
  ⟨v.1,Flow.Paths.join u.pos v.2⟩

def ping (d : Nat) (film : Film) (s : Bool) (p q : Point) :=
  ∃ n i, iterateSource (move d film s) (launch p) n=⟨.send i,q⟩

def shared (d : Nat) (film : Film) (p q : Point) :=
  ping d film false p q ∧ ping d film true p q

inductive Pass (d : Nat) (film : Film) : Nat → Point → Prop
  | first : Pass d film 0 Dwell.pin
  | next {k p q} : Pass d film k p → film p=false → shared d film p q → Pass d film (k+1) q

def alarm (d : Nat) (film : Film) := ∃ k p, Pass d film k p ∧ film p=true

variable {k : Nat} {p : Point}

theorem physical (x : Row) (d : Nat) (p q : Point) :
    touch x d p q ↔ shared d (tap x) p q := by
  rw [touch,hearAt,hearAt,itinerary,itinerary]
  rfl

theorem direct (x : Row) (d : Nat) :
    Pass d (tap x) k p ↔ Visit x d k p := by
  constructor
  · intro v
    induction v with
    | first => exact .first
    | next _ b z ih => exact .next ih b ((physical x d _ _).mpr z)
  · intro v
    induction v with
    | first => exact .first
    | next _ b z ih => exact .next ih b ((physical x d _ _).mp z)

theorem passive (M : Machine) (a : Nat) :
    Pass M.d (read M a) k p ↔ Encounter M a k p := by
  constructor
  · intro v
    induction v with
    | first => exact .first
    | next _ b z ih => exact .next ih b z
  · intro v
    induction v with
    | first => exact .first
    | next _ b z ih => exact .next ih b z

theorem sees (M : Machine) (a : Nat) : look (weave M a 0) = read M a :=
  funext (observed M a)

theorem real (x : Row) (d : Nat) : alarm d (tap x) ↔ event x d := by
  simp only [alarm,direct,event]

theorem replica (M : Machine) (a : Nat) :
    alarm M.d (look (weave M a 0)) ↔ report M a := by
  rw [sees]
  simp only [alarm,passive,report]

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Escort.Mate.Field
