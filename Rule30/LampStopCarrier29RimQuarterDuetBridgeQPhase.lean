import Rule30.LampStopCarrier29RimQuarterDuetBridgeQProgram

/-! A bounded adjustment to the appointment keeps one
absolute pair of exterior phases across every capacity, delay, program
and bank. Only the geometry enters that adjustment. -/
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
set_option maxRecDepth 15000
set_option maxHeartbeats 110000000
set_option exponentiation.threshold 2048

namespace Adjust.Quarter.Duet.Bridge.Rings.Scheduled
open Grid.Revisit.PhaseCounter
open Borrow
open HiddenTile.Register (detector)

def first (k d : Nat) (ds : List Bool) (q : Bank) := (offset k d ds q%5).toNat
def second (k d : Nat) (ds : List Bool) (q : Bank) :=
  (4*offset k (d+first k d ds q) ds q%7).toNat
def test (k d : Nat) (ds : List Bool) (q : Bank) :=
  d+first k d ds q+10*second k d ds q

variable (k d : Nat) (ds : List Bool) (q : Bank)

theorem bounds : d≤test k d ds q ∧ test k d ds q<d+65 := by
  unfold test second first
  omega

theorem five : offset k (d+first k d ds q) ds q%5=0 := by
  have shift (j : Nat) :
      offset k (d+j) ds q%5=(offset k d ds q-↑j)%5 := by
    have e : final k (d+j) ds q=final k d ds q+29*j := by
      unfold final after contact
      omega
    unfold offset Sensor.position Dock.port HiddenTile.Turn.origin HiddenTile.Turn.port
      HiddenTile.Buffer.center Dock.size
    rw [e]
    omega
  rw [shift]
  unfold first
  omega

theorem displacement (m : Nat) :
    offset k (d+10*m) ds q=offset k d ds q-2900*↑m := by
  have e : final k (d+10*m) ds q=final k d ds q+290*m := by
    unfold final after contact
    omega
  unfold offset Sensor.position Dock.port HiddenTile.Turn.origin HiddenTile.Turn.port
    HiddenTile.Buffer.center Dock.size
  rw [e]
  omega

private theorem align (u : Int) (a : u%5=0) : (u-2900*↑(4*u%7).toNat)%35=0 := by
  have f (m : Nat) : (u-2900*↑m)%35=(u-30*↑m)%35 := by
    rw [Int.sub_emod,Int.mul_emod]
    conv => rhs;rw [Int.sub_emod,Int.mul_emod]
    rfl
  rw [f]
  omega

theorem phase : offset k (test k d ds q) ds q%35=0 := by
  rw [test,displacement]
  exact align _ (five k d ds q)

theorem backgrounds (b : Bool) {w : List Bool} (h : d+64+w.length≤width k) :
    let j := test k d ds q
    let x := board k j b ds q w
    let T := final k j ds q
    (∀i<Landing.limit T T,x i=Launch.western i) ∧
    (∀i,19+↑(715*width k:Nat)≤i+offset k j ds q → x i=Wall.eastern 0 i) := by
  have l : fits k (test k d ds q) w := by
    have := bounds k d ds q
    unfold fits
    omega
  refine ⟨(reached b ds q l).past,fun i r => ?_⟩
  rw [board,Sensor.translate,raw,Wall.rightFrom _ _ (length l) _ (by rw [length l];simpa using r)]
  have := phase k d ds q
  rw [Wall.eastern,Wall.eastern,
    show (i+offset k (test k d ds q) ds q-↑(715*width k:Nat)+1)%35=
      (i-↑(715*0:Nat)+1)%35 by unfold width;omega]

theorem total (b : Bool) {w : List Bool} (h : d+64+w.length≤width k) :
    let j := test k d ds q
    let x := board k j b ds q w
    (∀i≤j+w.count true,
      let t := contact k i
      let f := decide (i=j+w.count true)
      run x t (↑t-1-offset k j ds q)=f ∧
      run x (t+2) (↑t-3-offset k j ds q)=Binary.Double.one f b) ∧
    ∀t,detector.fires (run x t) ↔ t=alarmDate k j ds q ∧ assigned w b ds q=0 := by
  have l : fits k (test k d ds q) w := by
    have := bounds k d ds q
    unfold fits
    omega
  exact ⟨ongoing b ds q l,alarm b ds q l⟩

end Adjust.Quarter.Duet.Bridge.Rings.Scheduled
end Rule30.LampStop.Carrier29.Rim
