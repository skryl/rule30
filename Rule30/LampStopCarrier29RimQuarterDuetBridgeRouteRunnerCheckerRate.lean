import Rule30.LampStopCarrier29RimQuarterDuetBridgeRouteRunnerCheckerPacket

/-! Align both command polarities at an arbitrary binary
level. No running count enters the choice of charge length. -/
namespace Rule30.LampStop.Carrier29.Rim
open RingScan Carry
open Ruler (frame)
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel
open Grid.Revisit.Visit
open Quad.Pulse.Beat.Toggle (trit Shows)
open Quad.Pulse.Beat.Toggle.Meet

set_option Elab.async false
set_option maxRecDepth 3400
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 8192

namespace Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
namespace Product.Checker
open Rearm (West Machine)
namespace Dial
/-- For a transmitted one, spend 2d+1 charges so that 29d+26
contributes zero through the observed digit, including that digit. -/
def adjust : Nat → Nat × Nat
  | 0 => (0,26)
  | i+1 =>
    let (d,r) := adjust i
    if r%2=0 then (d,r/2) else (d+2^i,(r+29)/2)

theorem adjusted (i : Nat) :
    29*(adjust i).1+26=2^i*(adjust i).2 ∧ (adjust i).1<2^i := by
  induction i with
  | zero => decide
  | succ i ih =>
    rw [adjust,Nat.pow_succ]
    generalize e : adjust i=z at *
    obtain ⟨d,r⟩ := z
    simp only at ih ⊢
    split
    · simp only
      rw [Nat.mul_assoc,show 2*(r/2)=r by omega]
      omega
    simp only
    rw [Nat.mul_assoc,show 2*((r+29)/2)=r+29 by omega,Nat.mul_add (2^i) r 29]
    omega

def weight (i : Nat) := 2*(adjust (i+1)).1+1
def budget (i m : Nat) := 2^(i+1)*m
def sum (i m : Nat) (a : Bool) := budget i m+weight i*a.toNat
def units (i m : Nat) (a : Bool) := 29*m+2*(adjust (i+1)).2*a.toNat

theorem size (i : Nat) : 0<weight i ∧ weight i<4*2^i := by
  have h := (adjusted (i+1)).2
  unfold weight
  rw [Nat.pow_succ] at h
  omega

theorem arithmetic (i m : Nat) (a : Bool) :
    low (sum i m a)=a ∧ laps (sum i m a)=2^i*units i m a ∧ low (units i m a)=low m := by
  have d := (adjusted (i+1)).1
  rw [Nat.pow_succ,Nat.mul_assoc] at d
  have g : low (sum i m a)=a := by
    unfold low sum budget weight
    rw [Nat.pow_succ,Nat.mul_comm (2^i) 2,Nat.mul_assoc]
    cases a <;> simp <;> omega
  refine ⟨g,?_,?_⟩
  · rw [laps,g,sum,budget,weight,units,Nat.pow_succ,Nat.mul_comm (2^i) 2,Nat.mul_assoc]
    cases a <;> simp only [Bool.toNat_false,Bool.toNat_true,Nat.mul_zero,
      Nat.mul_one,Nat.add_zero,Nat.mul_add,Nat.mul_left_comm (2^i) 29] <;> omega
  unfold low units
  cases a <;> simp <;> omega

theorem far (i : Nat) (l : 2≤i) : 5≤tap i := by
  have e : tap 0=3 := by decide +kernel
  have u (j : Nat) : 3+j≤tap j := by
    induction j with
    | zero => omega
    | succ j ih =>
      have d : tap j<tap (j+1) := meter.grows j
      omega
  have := u i
  omega
end Dial
end Product.Checker

end Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
end Rule30.LampStop.Carrier29.Rim
