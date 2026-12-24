import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortLaunchPay

/-!
Three bounded observations on one stationary cell recover the coefficient, residue and constant of a live row.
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

namespace Launch

variable {M : Machine} {x : Row} {G i a z w : Nat}

def Fields (x : Row) (G a z w : Nat) :=
  a<G ∧ z≤G ∧ w<G ∧ Charged.First (fun j => !op x j) (a+1) ∧
    Charged.First (weight x G) z ∧ Charged.First (fun j => !pay x G j) w

theorem directEarliest {s : Nat → Bool} {n k : Nat} (p : ∀j≤n,s j=(j==n)) :
    Charged.First (fun j => !s j) k ↔ k=n := by
  refine Charged.earliest ?_
  intro j l
  rw [p _ l]
  by_cases t : j=n
  · simp [t]
  rw [beq_eq_false_iff_ne.mpr t,bne_iff_ne.mpr t]
  rfl

theorem decoded (h : Room M G) (f : Live x M G i) (l : ¬M.done i) :
    Fields x G a z w ↔
      a=(Charged.line M i).a ∧ z=Balanced.weight M i ∧ w=payment M i := by
  have e : Charged.opcode M i=(Charged.line M i).a+1 := by
    unfold Charged.opcode Charged.line
    cases t : M.lookup i with
    | none => exact False.elim (l t)
    | some _ => rfl
  have b := h.2 i
  rw [Fields,directEarliest (s:=op x) (n:=Charged.opcode M i) (fun _ => opcode h f),
    Charged.earliest (i:=Balanced.weight M i) (b:=weight x G) (fun _ => pulseWeight h f),
    directEarliest (s:=pay x G) (n:=payment M i) (fun _ => pulsePayment h f),e]
  rw [e] at b
  omega

def digit (a z : Nat) := (z-1)/a
def term (d w : Nat) := (w-1)/d+1

theorem split (g : Growing M) (l : ¬M.done i) :
    digit (Charged.line M i).a (Balanced.weight M i)=i%M.d ∧
    term M.d (payment M i)=(Charged.line M i).b := by
  have a : 0<(Charged.line M i).a := by have := (g i l).1;omega
  refine ⟨?_,?_⟩
  · rw [digit,Balanced.weight,Nat.add_sub_cancel,Nat.mul_div_cancel_left _ a]
  have b : 0<(Charged.line M i).b := by
    have y := Spine.positive g l
    rw [payment,Balanced.fee] at y
    split at y <;> omega
  rw [term,payment,Balanced.fee,if_neg (by omega),Nat.add_sub_cancel,
    Nat.mul_div_cancel_left _ M.pos,Nat.sub_add_cancel b]

end Launch

end Escort

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
