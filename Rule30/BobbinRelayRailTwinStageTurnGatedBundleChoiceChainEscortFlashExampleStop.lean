import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortFlashExample

/-!
On a shared periodic program, one raw bit in the second instruction distinguishes halting from an infinite loop.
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

theorem running (x y k : Nat) : ¬Two.stopped exampleCode
    (iterateSource (Two.step exampleCode) (⟨2,x,y⟩ : Two.Ray.State 3) k) := by
  induction k generalizing y with
  | zero => simp [iterateSource,Two.stopped,exampleCode]
  | succ k ih => exact ih (y+1)

theorem stops (x y : Nat) : seen (exampleRow x y) demo.d ↔ x=0 := by
  have t := event tiny.1 tiny.2 (prepared demo (input x y)) (positive (startState x y))
  rw [exampleRow,t,demo,input,Spine.faithful exampleCode _ clean]
  constructor
  · rintro ⟨k,h⟩
    cases x with
    | zero => rfl
    | succ x =>
      cases k with
      | zero => cases h
      | succ k =>
        cases k with
        | zero => cases h
        | succ k => exact False.elim (running x (y+1) k h)
  rintro rfl
  exact ⟨2,rfl⟩

theorem alternate (x y : Nat) :
    let i := input x y
    let p := strike demo.d i i
    let q := strike demo.d i (later x y)
    let w := exampleRow x y
    Visit w demo.d 0 p ∧ matchesAt w p 66938415 ∧
    Visit w demo.d 1 q ∧
    guard w (probe q 3)=(if x=0 then (true,false) else (false,true)) ∧
    (tap w (probe q 3)=true ↔ seen w demo.d) := by
  have f := prepared demo (input x y)
  have l : ¬demo.done (input x y) := by rw [←Trigger.zero,common];decide
  have h := Nat.le_of_lt (grows tiny.2 l)
  have z := word f h 3 (by decide)
  rw [show demo.next (input x y)=later x y from rfl,different] at z
  have a := (first (p:=strike demo.d (input x y) (input x y)) f).mpr rfl
  have b := word f (Nat.le_refl _)
  rw [common] at b
  refine ⟨.first a,b,.more (.first a) ((turns tiny.1 tiny.2 f
    (positive (startState x y)) (Nat.le_refl _)).mpr ⟨l,rfl⟩),?_,?_⟩
  · dsimp only [exampleRow]
    rw [z]
    by_cases e : x=0 <;> simp only [e,if_pos,if_neg] <;> decide +kernel
  dsimp only
  rw [stops]
  have u (w : Row) (p : Point) : tap w p=(guard w p).1 := rfl
  rw [u,exampleRow,z]
  by_cases e : x=0 <;> simp only [e,if_pos,if_neg] <;> decide +kernel

end Escort.Flash

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
