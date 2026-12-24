import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortFlashExampleStop

/-!
Five possible multipliers. A pulse delay supplies the additive correction for every compiled instruction.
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

open Two.Ray (Label Table)
variable {M : Machine} {j h m : Nat}

def lane (h : Nat) := h=2 ∨ h=3 ∨ h=6 ∨ h=12 ∨ h=18

theorem bounds (l : lane h) : 2≤h ∧ h≤18 := by unfold lane at l;omega

def key (M : Machine) (j : Nat) := 42*M.d/(Charged.line M j).a
def delay (M : Machine) (j : Nat) := key M j*(Charged.line M j).b-42*(j%M.d)

def Supported (M : Machine) := Flash.Fast M ∧ Trigger.Supports M ∧
  ∀j,¬M.done j → lane (key M j) ∧ key M j*(Charged.line M j).a=42*M.d

theorem supported (u : Table m) : Supported (Spine.compile u) := by
  refine ⟨Flash.scaled u,Trigger.supported u,?_⟩
  intro i l
  have shape (r : Nat) (j : Two.Instr (Label m)) (e : Two.Residue.Line)
      (t : Spine.order r j=some e) :
      ∃h,lane h ∧ 0<e.a ∧ h*e.a=42*Two.Residue.radix m := by
    cases j <;> simp only [Spine.order] at t
    all_goals try split at t
    all_goals cases t
    all_goals dsimp only [Spine.lifted,Two.Residue.line,Two.Residue.radix]
    all_goals first
      | exact ⟨2,by unfold lane;omega⟩
      | exact ⟨3,by unfold lane;omega⟩
      | exact ⟨6,by unfold lane;omega⟩
      | exact ⟨12,by unfold lane;omega⟩
      | exact ⟨18,by unfold lane;omega⟩
  unfold key Charged.line
  cases eq : (Spine.compile u).lookup i with
  | none => exact False.elim (l eq)
  | some e =>
    obtain ⟨h,y,a,b⟩ := shape (i%(Spine.compile u).d/(m+1)) (u (Two.Residue.read m _)) e eq
    have v : 42*(Spine.compile u).d=h*e.a := b.symm
    change lane (42*(Spine.compile u).d/e.a) ∧ 42*(Spine.compile u).d/e.a*e.a=42*(Spine.compile u).d
    rw [v,Nat.mul_div_cancel _ a]
    exact ⟨y,rfl⟩

theorem waitBounds (s : Supported M) (l : ¬M.done j) :
    0<delay M j ∧ delay M j<1152*M.d ∧
    delay M j+42*(j%M.d)=key M j*(Charged.line M j).b := by
  obtain ⟨u,e⟩ := s.2.2 j l
  have b := bounds u
  have k := Nat.mul_lt_mul_of_pos_left (s.1.1.2 j l) (by omega : 0<key M j)
  have a := Nat.mul_le_mul_right (Charged.line M j).b b.2
  have v := (s.2.1 j).2
  have := Nat.mod_lt j M.pos
  unfold Trigger.radix at v
  unfold delay
  omega

theorem law (s : Supported M) (l : ¬M.done j) :
    key M j*M.next j=42*j+delay M j := by
  have p := (waitBounds s l).2.2
  have e := Nat.mod_add_div j M.d
  rw [Launch.value l,Nat.mul_add,←Nat.mul_assoc,(s.2.2 j l).2,Nat.mul_assoc]
  omega

end Escort.Dwell

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
