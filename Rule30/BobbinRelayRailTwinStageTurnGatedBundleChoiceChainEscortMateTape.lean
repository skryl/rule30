import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortMatePack

/-!
Header and delay bits on the common physical program.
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

variable {M : Machine} {d h j k r m : Nat} {s : Bool}

def pattern (M : Machine) (j h : Nat) :=
  if h=0 then Trigger.card M j==0 else (Trigger.card M j != 0) && (Dwell.key M j==h)

def script (M : Machine) (r : Nat) :=
  let j := index M.d r
  if r%tile M.d<64 then pattern M j (r%tile M.d) else
    (Trigger.card M j != 0) && (rank M.d r==Dwell.delay M j) && (head M.d r==Dwell.key M j)

def tape (M : Machine) : Flow.Program := fun r => (script M r).toNat

theorem fits (M : Machine) : Trigger.Fits 3 (tape M) := by
  intro r;rw [tape];cases script _ _ <;> decide

theorem plain (t : j%M.d=k%M.d) :
    Trigger.card M j=Trigger.card M k ∧ Dwell.key M j=Dwell.key M k ∧ Dwell.delay M j=Dwell.delay M k := by
  have u : M.lookup j=M.lookup k := congrArg M.rows (Fin.ext t)
  have p : Charged.line M j=Charged.line M k := by rw [Charged.line,Charged.line,u,t]
  exact ⟨Trigger.sameCard t,by rw [Dwell.key,Dwell.key,p],by rw [Dwell.delay,Dwell.delay,Dwell.key,Dwell.key,t,p]⟩

theorem firstRead (b : h<64) (M : Machine) (j : Nat) :
    (1==tape M (pitch M.d*j+h))=pattern M j h := by
  obtain ⟨u,_,z⟩ := header M.pos b j
  rw [tape,script,z,u,if_pos b]
  cases pattern _ _ _ <;> rfl

theorem marker (M : Machine) (e : Dwell.lane h) (s : Bool) (v : 0<m) (b : m<1152*M.d) (j : Nat) :
    (1==tape M (pitch M.d*j+offset M.d s h m))=true ↔
      ¬M.done j ∧ m=Dwell.delay M j ∧ h=Dwell.key M j := by
  let r := pitch M.d*j+offset M.d s h m
  have y := (size M.pos).2.2.1
  obtain ⟨a,l,w,t⟩ := address M.pos e s v b j
  have z : index M.d r%M.d=j%M.d := by
    unfold r
    rw [index,adjust,if_neg (by omega),l,w,t,Nat.add_right_comm,Nat.add_sub_cancel,
      period,Nat.mul_assoc,←Nat.mul_add,Nat.mul_div_cancel_left _ y,Nat.add_mul_mod_self_left]
  obtain ⟨c,z₁,z₂⟩ := plain (M:=M) z
  change (1==tape M r)=true ↔ _
  change 64≤r%tile M.d at a
  change head M.d r=h at w
  change rank M.d r=m at t
  rw [tape,script,if_neg (by omega),c,z₁,z₂,w,t,←Trigger.zero]
  rw [show ∀b : Bool,(1==b.toNat)=b by decide]
  simp [and_assoc]

end Escort.Mate

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
