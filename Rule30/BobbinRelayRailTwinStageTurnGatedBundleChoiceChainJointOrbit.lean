import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainJointClear
import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainOrbitShared

/-!
One high stage on a fixed spacetime lattice for every unbounded rear.
The other sample at that very site is high exactly before the crossing.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Joint

variable {f : Tape → Tape} {n B i j r : Nat}

def idle : Flow.Program := fun _ => 0

theorem idleWord (j : Nat) : Flow.film idle j=Orbit.stripe j := by
  funext z
  induction z using Nat.strongRecOn generalizing j with
  | ind z ih =>
    rw [Flow.splitFilm,Flow.emit,Rec.concat]
    change (if z<21796 then Orbit.slab (j != 0) z
      else Flow.film idle (Divide.reload 0 j) (z-21796))=Orbit.stripe j z
    split
    · rename_i e
      rw [Orbit.stripe,Nat.div_eq_of_lt e,Nat.mod_eq_of_lt e,Nat.sub_zero]
    rename_i e
    rw [ih (z-21796) (by omega),Orbit.stripe,Orbit.stripe,
      show Divide.reload 0 j=j-1 by cases j <;> simp [Divide.reload],
      show j-1-(z-21796)/21796=j-z/21796 by omega,
      show (z-21796)%21796=z%21796 by omega]

theorem launch (f : Tape → Tape) (n B j : Nat) :
    Flow.row f n B j idle=Orbit.launch f n B j := by
  rw [Flow.row,Flow.ready,idleWord]
  rfl

theorem idleTime (r : Nat) :
    Flow.elapsed idle r=14850*r ∧ Flow.distance idle r=21796*r := by
  induction r with
  | zero => exact ⟨rfl,rfl⟩
  | succ r ih =>
    rw [Flow.elapsed,Flow.distance,ih.1,ih.2,
      show Flow.rate (idle r)=990 by rfl,show Flow.size (idle r)=21796 by rfl]
    omega

theorem track (p : Supports f n B i j) (r : Nat) :
    let y := Orbit.launch f n B j
    let t := 292+15*i+14850*r
    let z : Int := 292+15*(i:Int)-6946*(r:Int)
    Rule30.run y t z=decide (r<j) ∧ Rule30.run y (t+1) z=(r==j) := by
  have e := address p idle r
  have a : site idle r i=292+15*(i:Int)-6946*(r:Int) := by
    rw [site,tick,(idleTime r).1,(idleTime r).2]
    omega
  dsimp only [flash,busy] at e
  rw [launch,a,tick,(idleTime r).1,
    show 14850*r+293+15*i=292+15*i+14850*r+1 by omega,Nat.add_sub_cancel] at e
  exact e.symm

theorem literal (i j r : Nat) :
    let t := 292+15*i+14850*r
    let z : Int := 292+15*(i:Int)-6946*(r:Int)
    Rule30.run (Orbit.encode i j) t z=decide (r<j) ∧
    Rule30.run (Orbit.encode i j) (t+1) z=(r==j) :=
  track (square (Nat.le_max_left i j) (Nat.le_max_right i j)) r

/-- The same spacetime lattice for every input with front zero.
Exactly one cell is high, and its index is the arbitrary rear value. -/
theorem oneHigh (j r : Nat) :
    Rule30.run (Orbit.encode 0 j) (293+14850*r) (292-6946*(r:Int))=true ↔ r=j := by
  have h := (literal 0 j r).2
  rw [show 293+14850*r=292+15*0+14850*r+1 by omega,
    show (292-6946*(r:Int))=292+15*↑(0:Nat)-6946*(r:Int) by omega,h,beq_iff_eq]

end Joint

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
