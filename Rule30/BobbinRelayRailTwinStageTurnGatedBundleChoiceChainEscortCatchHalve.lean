import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortCatchRestore

/-!
The padded source has even multipliers and corrections. Dividing both by two preserves the instruction and selects the stock phase using the low bit of the new argument.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Escort
open Two.Residue (Machine)
open Balanced (Room bank scale beat linePort bounded payment Active)
open Flow.Paths (Point tap localStep)
open Junction (repeatable invoice)
open Spine (Growing)

namespace Catch
open Flow.Paths (join)

variable {M : Machine} {m i : Nat}

def Halves (M : Machine) :=
  M.d%2=0 ∧ ∀i,¬M.done i → (Charged.line M i).a%2=0

theorem paired (u : Two.Ray.Table m) : Halves (Wake.Dial.Signal.machine u) := by
  have v : (Wake.Dial.Signal.pad m+1)%2=0 := by unfold Wake.Dial.Signal.pad;omega
  have e {r : Nat} {j : Two.Instr (Two.Ray.Label (Wake.Dial.Signal.pad m))} {p : Two.Residue.Line}
      (h : Spine.order r j=some p) : p.a%2=0 := by
    cases j <;> simp only [Spine.order] at h
    all_goals try split at h
    all_goals cases h
    all_goals rw [Spine.lifted,Two.Residue.line,Nat.mul_mod,v,Nat.zero_mul,Nat.zero_mod]
  refine ⟨?_,?_⟩
  · change ((Wake.Dial.Signal.pad m+1)*6)%2=0
    omega
  intro k l
  unfold Charged.line
  cases eq : (Wake.Dial.Signal.machine u).lookup k with
  | none => exact False.elim (l eq)
  | some p =>
    have t : Spine.order (k%(Wake.Dial.Signal.machine u).d/(Wake.Dial.Signal.pad m+1))
        (Wake.Dial.Signal.table u (Two.Residue.read (Wake.Dial.Signal.pad m) (k%(Wake.Dial.Signal.machine u).d)))=some p := eq
    exact e t

theorem half (g : Growing M) (s : Halves M) (l : ¬M.done i) :
    0<Spine.gain M i/2 ∧
    Spine.gain M i/2+((Charged.line M i).a/2)*i=M.d/2*M.next i := by
  have q := (g i l).2
  have e := Tandem.compiled g l
  have t : ∀a b : Nat,a%2=0 → a*b=2*(a/2*b) := by
    intro a b h
    rw [←Nat.mul_assoc,show 2*(a/2)=a by omega]
  rw [t _ _ (s.2 i l),t M.d _ s.1] at e
  omega

theorem parity (h : 0<m) (s : m%2=0) (i n : Nat) :
    (2*m*i+m/2*n)%m=0 ↔ n%2=0 := by
  have e : 2*(m/2)=m := by omega
  rw [Nat.mul_assoc 2,Nat.mul_comm 2 (m*i),Nat.mul_assoc m,Nat.add_comm,Nat.add_mul_mod_self_left]
  rcases Nat.mod_two_eq_zero_or_one n with a|a
  · have v : n=2*(n/2) := by omega
    rw [v,←Nat.mul_assoc,Nat.mul_comm (m/2),e,Nat.mul_mod_right]
    omega
  have v : n=1+2*(n/2) := by omega
  rw [v,Nat.mul_add,Nat.mul_one,←Nat.mul_assoc,Nat.mul_comm (m/2) 2,e,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)]
  omega

end Catch

end Escort

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
