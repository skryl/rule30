import Rule30.BobbinRelayRailTwinSelect
import Rule30.BobbinRelayRailFifteenGrowthRepeat
import Rule30.BobbinRelayRailFifteenBranchPickFlipBoot

/-!
The selector starts with two pulses and exactly one variable cell at
ray 28. All later records use the same stock for both inputs. The
optional two-tick prelude makes the variable cell a generated signal.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin
open RingScan Carry Shadow.Control Counter
set_option Elab.async false
set_option maxHeartbeats 2000000

def supply (s : Tape) := Growth.Repeat.stage (fill cold s)
def enter (b : Bool) (s : Tape) := Flip.init (!b) (supply s)
def prelude (b : Bool) (s : Tape) := Flip.source (!b) (supply s)

theorem single (b v : Bool) (s : Tape) : replace (enter b s) 28 (!v)=enter v s :=
  Flip.initChange _ _ _

theorem pin (b : Bool) (s : Tape) : enter b s 28=(!b) := Flip.initPin _ _

theorem oneInput (b v : Bool) (s : Tape) : replace (prelude b s) 28 v=prelude v s := by
  have e := Flip.sourceChange (!b) (!v) (supply s)
  rw [Bool.not_not] at e
  exact e

theorem input (b : Bool) (s : Tape) : prelude b s 28=b := by
  rw [prelude,Flip.sourcePin,Bool.not_not]

theorem generated (b : Bool) (s : Tape) : steps (prelude b s) 2=enter b s :=
  Flip.generated _ _

theorem initial (b : Bool) (s : Tape) :
    At (steps (enter b s) 27) 86 (Flip.line b 2) ∧
    state (steps (steps (enter b s) 27) 1) 86=cold ∧
    drop (steps (enter b s) 27) 86=s := by
  obtain ⟨a,w⟩ := Growth.Repeat.advance (n:=44) (s:=fill cold s)
    (by decide) (Flip.boot (!b) (supply s)) (Flip.tail _ _)
  rw [Bool.not_not] at a
  obtain ⟨c,f⟩ := Flip.head a
  change state (steps (enter b s) 28) 86=cold at c
  change At (scan (push (steps (enter b s) 27))) 86 (Flip.line b 2) at f
  change drop (steps (enter b s) 28) 86=fill cold s at w
  rw [RingScan.recover] at f
  refine ⟨f,c,?_⟩
  have t := handover (steps (enter b s) 28) 86
  rw [w,c,unpack] at t
  change drop (scan (push (steps (enter b s) 27))) 86=s at t
  rwa [RingScan.recover] at t

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin
