import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortMateFieldPhase

/-! A finite local update for the west-moving half-line. Its only memory
is the fractional phase at the first cell outside it. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Escort.Mate.Field
open Two.Residue (Machine)
open Balanced (beat)
open Flow.Paths (Point tap)
open Dwell (Supported)
set_option Elab.async false
set_option maxRecDepth 8000
set_option maxHeartbeats 3000000

inductive Shade
  | inside
  | boundary (r : Phase)
  | outside

def surface (w : Int) (r : Phase) (x : Int) : Shade :=
  if x<w then .inside else if x=w then .boundary r else .outside

def roll (here east : Shade) : Shade :=
  match here,east with
  | .inside,.boundary r => if slip r then .boundary (back r) else .inside
  | .boundary r,_ => if slip r then .outside else .boundary (back r)
  | _,_ => here

def change (w : Int) (r : Phase) := if slip r then w-1 else w

attribute [local irreducible] slip back

theorem transition (w x : Int) (r : Phase) :
    roll (surface w r x) (surface w r (x+1)) =
      surface (change w r) (back r) x := by
  by_cases a : x<w-1
  · have b : x+1<w := by omega
    have c : x<w := by omega
    have d : x<change w r := by unfold change;split <;> omega
    simp only [surface,if_pos b,if_pos c,if_pos d,roll]
  by_cases e : x=w-1
  · have b : x+1=w := by omega
    have c : x<w := by omega
    cases g : slip r <;> simp [surface,change,b,e,g,roll,show w-1<w by omega]
  by_cases f : x=w
  · cases g : slip r <;> simp [surface,change,f,g,roll,show ¬w<w-1 by omega,show w≠w-1 by omega]
  have b : ¬x<w := by omega
  have d : ¬x<change w r := by unfold change;split <;> omega
  have k : x≠change w r := by unfold change;split <;> omega
  simp only [surface,if_neg b,if_neg f,if_neg d,if_neg k,roll]

def shade (a t : Nat) := surface (edge a t) (rem a t)

theorem shadeStep (a t : Nat) (x : Int) :
    shade a (t+1) x=roll (shade a t x) (shade a t (x+1)) := by
  rw [shade,shade,drift,clock,transition]
  rfl

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Escort.Mate.Field
