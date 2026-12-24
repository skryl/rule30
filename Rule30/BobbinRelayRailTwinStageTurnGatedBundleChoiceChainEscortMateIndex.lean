import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortMateStride

/-!
The two pulse coordinates solve a single linear equation.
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

variable {d h : Nat}

def atIndex (d : Nat) (s : Bool) (j h m k : Nat) := shift d s*j+indexAt d s h m k
def point (d : Nat) (s : Bool) (j h m k : Nat) :=
  Flow.Paths.join (hit d s j) (pulse d s h m k)

theorem coordinates (e : Dwell.lane h) (s : Bool) (d j m k : Nat) :
    let p := point d s j h m k
    let r := atIndex d s j h m k
    p.2=543348*r ∧ p.1+15*(gear d*(m+k))=370290*r+15*(load d*j) := by
  have t := pulseBudget e s d m k
  rw [point,hit,Flash.wall,pulse,part,Balanced.sum,Spine.formula]
  unfold covered at t
  dsimp only [atIndex];omega

theorem speeds (e : Dwell.lane h) (d : Nat) :
    pace d false h=pace d true h+64*d*h := by
  have y := (rates false e d).2.2.2
  have t := (rates true e d).2.2.2
  simp [width,Nat.add_mul] at y t
  rw [Nat.mul_assoc]
  omega

theorem weights (d : Nat) :
    weight d true=weight d false+64*d*unit d ∧ period d=64*d*unit d*42 := by
  have t (u : Nat) : (64*u)*(d+1)=64*u+64*d*u ∧ 42*(64*u)*d=64*d*u*42 := by
    constructor
    · rw [Nat.mul_succ,Nat.mul_right_comm 64 u d,Nat.add_comm]
    rw [Nat.mul_comm 42,Nat.mul_right_comm (64*u) 42,Nat.mul_right_comm 64 u]
  change (64*unit d)*(d+1)=64*unit d*1+64*d*unit d ∧ _
  rw [Nat.mul_one]
  exact t _

theorem compare (a : 0<d) (e : Dwell.lane h) (j m k : Nat) :
    atIndex d false j h m k=atIndex d true j h m k ↔
    h*(m+k)=unit d*(42*j+m) := by
  obtain ⟨y,w⟩ := weights d
  have z : 0<64*d := by omega
  have v : 64*d*(unit d*(42*j+m))=64*d*unit d*42*j+64*d*unit d*m := by
    rw [←Nat.mul_assoc,Nat.mul_add,←Nat.mul_assoc]
  have b : atIndex d false j h m k=atIndex d true j h m k ↔
      64*d*(h*(m+k))=64*d*(unit d*(42*j+m)) := by
    rw [v,←Nat.mul_assoc (64*d) h]
    simp only [atIndex,indexAt,speeds e d,y,shift,Bool.false_eq_true,ite_false,ite_true,w,
      Nat.zero_mul,Nat.zero_add,Nat.add_mul]
    omega
  rw [b]
  exact ⟨Nat.eq_of_mul_eq_mul_left z,congrArg (fun v => 64*d*v)⟩

end Escort.Mate

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
