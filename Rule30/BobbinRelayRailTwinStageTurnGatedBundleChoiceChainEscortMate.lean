import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortDwellExample

/-!
Two independent local readers can approach a common meeting by different rules.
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

def unit (d : Nat) := 50000*d*(d+1)
def tile (d : Nat) := 64*unit d
def pitch (d : Nat) := 42*tile d
def period (d : Nat) := pitch d*d
def load (d : Nat) := pitch d*(d+1)
def gear (d : Nat) := 64*(42*(d+1))

def width (d : Nat) (side : Bool) := if side then d+1 else 1
def shift (d : Nat) (side : Bool) := if side then period d else 0
def weight (d : Nat) (side : Bool) := tile d*width d side
def pace (d : Nat) (side : Bool) (h : Nat) := 64*(42*(d+1)-width d side*h)
def spread (d : Nat) (side : Bool) (h : Nat) := weight d side+pace d side h
def tag (side : Bool) (h : Nat) := (if side then 40 else 20)+h

variable {d h : Nat} {s : Bool}

theorem size (a : 0<d) :
    1152*d<unit d ∧ 64<tile d ∧ 0<pitch d ∧ 0<period d ∧
    load d=pitch d+period d := by
  have e := Nat.le_mul_of_pos_right (50000*d) (show 0<d+1 by omega)
  have t : 0<pitch d := by unfold pitch tile unit;omega
  have y : 0<period d := Nat.mul_pos t a
  rw [load,Nat.mul_succ]
  unfold period pitch tile unit at *
  omega

theorem power (d : Nat) : load d=gear d*unit d := by
  rw [load,gear,pitch,tile]
  ac_rfl

theorem spacing (s : Bool) (e : Dwell.lane h) :
    2≤h ∧ h≤18 ∧ 20<tag s h ∧ tag s h<64 := by
  have := Dwell.bounds e
  cases s <;> simp [tag] <;> omega

theorem factor (s : Bool) (e : Dwell.lane h) (d : Nat) :
    width d s*h≤18*(d+1) := by
  have := Dwell.bounds e
  have y := Nat.mul_le_mul_left (d+1) this.2
  rw [Nat.mul_comm _ 18] at y
  cases s <;> simp [width] <;> omega

theorem rates (s : Bool) (e : Dwell.lane h) (d : Nat) :
    1536≤pace d s h ∧ pace d s h≤gear d ∧
    gear d≤2*pace d s h ∧ pace d s h+64*(width d s*h)=gear d := by
  have := factor s e d
  unfold pace gear
  omega

theorem law (s : Bool) (e : Dwell.lane h) (d : Nat) :
    pace d s h*unit d+weight d s*h=load d := by
  rw [power,←(rates s e d).2.2.2,Nat.add_mul,weight,tile]
  congr 1
  ac_rfl

end Escort.Mate

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
