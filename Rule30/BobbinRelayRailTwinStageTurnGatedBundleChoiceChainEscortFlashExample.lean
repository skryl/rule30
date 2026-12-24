import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortFlashFixed

/-!
An unbounded family with identical first command and different second commands.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Escort.Flash
open Two.Residue (Machine)
open Balanced (scale beat)
open Flow.Paths (Point tap localStep)
open Spine (Growing)

open GuardRun (guard)

def exampleCode : Two.Ray.Table 3 := fun q => match q.val with
  | 0 => .decX 1 3
  | 1 => .decX 2 3
  | 2 => .incY 2
  | _ => .halt

def demo := Spine.compile exampleCode
def startState (x y : Nat) : Two.Ray.State 3 := ⟨0,x+1,y+1⟩
def input (x y : Nat) := Spine.encode 13 (startState x y)
def exampleRow (x y : Nat) := source demo (input x y)
def later (x y : Nat) := demo.next (input x y)

theorem tiny : Small demo ∧ Fast demo := by
  exact ⟨⟨Trigger.supported exampleCode,by decide +kernel⟩,scaled exampleCode⟩

theorem clean : Spine.clean 13 := by unfold Spine.clean;decide

theorem aligned (x y : Nat) : input x y%demo.d=0 := by
  obtain ⟨a,b⟩ := Spine.residues clean (x+1) (y+1)
  have h : Spine.value 13 (x+1) (y+1)%6=0 := by omega
  change Two.Residue.write (0 : Two.Ray.Label 3) (Spine.value 13 (x+1) (y+1))%Two.Residue.radix 3=0
  rw [(Two.Residue.split _ _).1,h];rfl

theorem updated (x y : Nat) :
    later x y=Spine.encode 91 (m:=3) ⟨1,x,y+1⟩ := by
  rw [later,demo,input,Spine.action exampleCode clean _ (by
    simp [startState,Two.stopped,exampleCode])]
  simp [Two.step,startState,exampleCode,show (1 : Two.Ray.Label 3).val=1 by rfl]

theorem differentiated (x y : Nat) : later x y%demo.d=if x=0 then 13 else 1 := by
  obtain ⟨a,b⟩ := Spine.residues (Spine.multiply clean) x (y+1)
  rw [show 7*13=91 by decide] at a b
  rw [updated,Spine.encode]
  change Two.Residue.write (1 : Two.Ray.Label 3) _%Two.Residue.radix 3=_
  rw [(Two.Residue.split _ _).1]
  by_cases e : x=0
  · rw [if_pos e,show Spine.value 91 x (y+1)%6=3 by omega]
    rfl
  rw [if_neg e,show Spine.value 91 x (y+1)%6=0 by omega]
  rfl

theorem common (x y : Nat) : Trigger.card demo (input x y)=66938415 := by
  rw [Trigger.sameCard (M:=demo) (j:=0) (aligned x y)]
  decide +kernel

theorem different (x y : Nat) :
    Trigger.card demo (later x y)=if x=0 then 207420690 else 67491390 := by
  have e := differentiated x y
  by_cases u : x=0
  · rw [if_pos u] at e ⊢
    rw [Trigger.sameCard (M:=demo) (j:=13) e]
    decide +kernel
  rw [if_neg u] at e ⊢
  rw [Trigger.sameCard (M:=demo) (j:=1) e]
  decide +kernel

end Escort.Flash

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
