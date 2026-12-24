import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortTrigger

/-!
One address per frame. Three ordinary slots complete each trigger slot at the same duration and gain as the original four-slot format.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Escort.Trigger
open Two.Residue (Machine)
open Balanced (scale beat)
open Flow.Paths (Point tap localStep)
open Launch (guide flight)
open Spine (Growing)

set_option maxHeartbeats 800000

variable {u : Flow.Program} {G k j : Nat}

def Fits (G : Nat) (u : Flow.Program) := ∀k,u k+2≤G
def issue (G w j : Nat) :=
  if j=0 then slot G w else if j=1 then Balanced.adjust G 1 else Balanced.direct G 0

def bank (G : Nat) (u : Flow.Program) : Flow.Program := fun s =>
  issue G (u (s/(G+G)/4)) (s/(G+G)%4) (s%(G+G))

theorem enough (h : Fits G u) : 2≤G := by have := h 0;omega

theorem offset (h : Fits G u) (m : Nat) :
    Flow.after (bank G u) (Balanced.base G m)=bank G (Flow.after u m) := by
  have a := enough h
  funext k
  dsimp only [Flow.after,bank,Balanced.base]
  rw [Nat.add_mul_div_left _ _ (by omega),Nat.add_mul_mod_self_left,
    Nat.add_mul_div_left _ _ (by omega),Nat.add_mul_mod_self_left]

theorem one (h : Fits G u) (k : Nat) (l : j<4) :
    Balanced.Slot (bank G u) (Balanced.arm G k j) G (issue G (u k) j) := by
  have z := enough h
  intro a y
  have t : Balanced.arm G k j+a=a+(G+G)*(j+4*k) := by rw [Balanced.arm,Balanced.base,Nat.mul_add];omega
  rw [bank,t,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt y,
    Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt y,Nat.zero_add,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt l,
    Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt l,Nat.zero_add]

theorem start (h : Fits G u) (k : Nat) :
    Balanced.Slot (bank G u) (Balanced.base G k) G (slot G (u k)) := by
  simpa [Balanced.arm,issue] using one h k (j:=0) (by decide)

def Fresh (G : Nat) (u : Flow.Program) (k : Nat) :=
  Balanced.Ready (bank G u) (Balanced.base G k) (Balanced.scale G*k) (G*(4*k))

theorem frame (h : Fits G u) (x : Fresh G u k) : Fresh G u (k+1) := by
  have z := enough h
  have a := cleared (h k) x (start h k)
  have s : Balanced.Slot (bank G u) (Balanced.base G k+(G+G)) G (Balanced.adjust G 1) := by
    simpa [Balanced.arm,issue] using one h k (j:=1) (by decide)
  have b := Balanced.cleanAdjust (by decide) (by omega) a s
  rw [show Balanced.base G k+(G+G)+(G+G)=Balanced.arm G k 2 by rw [Balanced.arm];omega] at b
  have x₂ : Balanced.Slot (bank G u) (Balanced.arm G k 2) G (Balanced.direct G 0) := by
    simpa [issue] using one h k (j:=2) (by decide)
  have x₃ : Balanced.Slot (bank G u) (Balanced.arm G k 3) G (Balanced.direct G 0) := by
    simpa [issue] using one h k (j:=3) (by decide)
  have c := Balanced.cleanDirect (w:=0) (by omega) b x₂
  rw [←Balanced.further] at c
  have q := Balanced.cleanDirect (w:=0) (by omega) c x₃
  rw [←Balanced.further,Balanced.full] at q
  have f : Balanced.scale G*k+G+(2*G-1)+G+G=Balanced.scale G*(k+1) := by
    rw [Nat.mul_succ,Balanced.scale]
    omega
  have p : G*(4*k)+G+G+G+G=G*(4*(k+1)) := by rw [Nat.mul_succ,Nat.mul_add];omega
  rw [f,p] at q
  exact q

theorem complete (h : Fits G u) (k : Nat) : Fresh G u k := by
  induction k with
  | zero => simp [Fresh,Balanced.Ready,Balanced.base,Flow.state,Flow.earned,Tag.Return.fuel]
  | succ k ih => exact frame h ih

theorem span (h : Fits G u) (k : Nat) :
    Flow.elapsed (bank G u) (Balanced.base G k)=30840*(G*(4*k)) ∧
    Flow.distance (bank G u) (Balanced.base G k)=45279*(G*(4*k)) := by
  rw [(Tag.Return.motion ..).1,(Tag.Return.motion ..).2,(complete h k).2.2,Balanced.base,Nat.add_mul]
  omega

end Escort.Trigger

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
