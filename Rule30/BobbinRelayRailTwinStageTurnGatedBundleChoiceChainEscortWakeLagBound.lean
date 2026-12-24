import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortWakeLagSource

/-! Choose the same two window lengths before learning the new register. For a compiled table the old quotient alone suffices. In particular the source label need not enter this choice. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

namespace Chain.Escort.Wake.Lag
open Two.Residue (Machine)
open Balanced (Room Active)

open Two.Ray (Table)
variable {M : Machine} {x : Row} {G d i n l m : Nat}

def cap (d q : Nat) := 21*d*q+63*d
def allowance (G d q : Nat) := budget G d (cap d q)

theorem extent (u : Table m) (t : ¬(Spine.compile u).done i) :
    let d := (Spine.compile u).d
    (Spine.compile u).next i ≤ cap d (i/d) ∧ cap d (i/d) ≤ 32*(Spine.compile u).next i := by
  have a := (Flash.scaled u).2 i t
  obtain ⟨_,b,c,e⟩ := Spine.width u i t
  have r : (Spine.compile u).next i=(Charged.line (Spine.compile u) i).a*(i/(Spine.compile u).d)+
      (Charged.line (Spine.compile u) i).b := by
    unfold Machine.next Charged.line
    cases h : (Spine.compile u).lookup i with
    | none => exact False.elim (t h)
    | some z => rfl
  let d := (Spine.compile u).d
  have y := Nat.mul_le_mul_right (i/d) a
  change (Charged.line (Spine.compile u) i).a ≤ 21*d at b
  change (Charged.line (Spine.compile u) i).b < 63*d at e
  have z := Nat.mul_le_mul_right (i/d) b
  rw [Nat.mul_assoc 2] at y
  rw [Nat.mul_assoc 21] at z
  change 2*d ≤ (Charged.line (Spine.compile u) i).a at a
  change _= (Charged.line (Spine.compile u) i).a*(i/d)+_ at r
  change (Spine.compile u).next i ≤ cap d (i/d) ∧ cap d (i/d) ≤ 32*(Spine.compile u).next i
  rw [cap,Nat.mul_assoc 21]
  change 2*(d*(i/d))≤_ at y
  omega

theorem increasing (G d : Nat) (z : i≤m) : budget G d i≤budget G d m :=
  Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ z)

theorem fits (h : Room M G) (u : n≤32*l) (v : 0<l) :
    budget G M.d n+length G M.d < duration G M.d*(3*l) := by
  have a := fraction h n
  have j := Nat.mul_le_mul_left (duration G M.d) u
  have t := Nat.mul_le_mul_left (duration G M.d) (show 1≤l by omega)
  rw [Nat.mul_one] at t
  rw [Nat.mul_left_comm _ 32] at j
  rw [Nat.mul_left_comm _ 3]
  obtain ⟨w,z,r⟩ := stride h
  omega

end Chain.Escort.Wake.Lag

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
