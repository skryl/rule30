import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortDwellAddress

/-!
A terminal bit at each impact and one high on exactly one delay lane, precompiled from the transition table.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Escort.Dwell
open Two.Residue (Machine)
open Balanced (scale beat)
open Flow.Paths (Point tap localStep)
open Spine (Growing)

variable {M : Machine} {d h m j k r : Nat}

def flag (M : Machine) (j m h : Nat) :=
  if m=0 then Trigger.card M j==0
  else (Trigger.card M j != 0) && (m==delay M j) && (h==key M j)

def tape (M : Machine) : Flow.Program := fun r =>
  (flag M (index M.d r) (rank M.d r) (wire M.d r)).toNat

theorem fits (M : Machine) : Trigger.Fits 3 (tape M) := by
  intro k
  rw [tape]
  cases flag _ _ _ _ <;> decide

theorem same (e : j%M.d=k%M.d) (m h : Nat) : flag M j m h=flag M k m h := by
  have u : M.lookup j=M.lookup k := congrArg M.rows (Fin.ext e)
  have p : Charged.line M j=Charged.line M k := by rw [Charged.line,Charged.line,u,e]
  rw [flag,flag,Trigger.sameCard e,delay,delay,key,key,e,p]

theorem read (b : m<1152*M.d) (l : h<20) (j : Nat) :
    tape M (span M.d*j+offset M.d m h)=(flag M j m h).toNat := by
  obtain ⟨a,y,v⟩ := phase M.pos b l j
  rw [tape,a,y,same v]

theorem moved (p : 0<d) (r : Nat) :
    rank d (r+charge d)=rank d r ∧ wire d (r+charge d)=wire d r ∧
      index d (r+charge d)=index d r+d := by
  have t := (measures p).2.2
  have e : (r+charge d)%cell d=r%cell d := by
    rw [charge,span,Nat.mul_comm 42,Nat.mul_assoc,Nat.add_mul_mod_self_left]
  have x : rank d (r+charge d)=rank d r := by rw [rank,rank,e]
  have y : wire d (r+charge d)=wire d r := by rw [wire,wire,e]
  refine ⟨x,y,?_⟩
  have z (v : Nat) : (r+charge d+charge d*v-v)/span d=(r+charge d*v-v)/span d+d := by
    have a := Nat.le_mul_of_pos_left v t.2.1
    rw [show r+charge d+charge d*v-v=r+charge d*v-v+span d*d by rw [←show charge d=span d*d from rfl];omega,
      Nat.add_mul_div_left _ _ t.1]
  rw [index,index,x,y]
  exact z _

theorem repeated (M : Machine) : Flow.after (tape M) (charge M.d)=tape M := by
  funext k
  obtain ⟨x,y,z⟩ := moved M.pos k
  rw [Flow.after,tape,tape,x,y,z,same (M:=M) (Nat.add_mod_right _ M.d)]

end Escort.Dwell

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
