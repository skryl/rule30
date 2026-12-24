import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainSpinePath

/-!
One finite observer scans each bounded field in chronological order.
No query after the successful one is needed.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 1200
set_option maxHeartbeats 1500000

namespace Chain

namespace Spine
open Two.Residue (Machine)
open Balanced (Room bank scale beat linePort bounded payment)
open Flow.Paths (Point tap localStep)
open Junction (repeatable invoice)

variable {M : Machine} {x : Row} {G i a k z w : Nat}

/-- After the trigger, check stop first. The remaining searches start
at one and stop on the first low, high and low respectively. -/
def scans (x : Row) (G d k a z w : Nat) :=
  let A := Junction.pace G d
  0<a ∧ a<G ∧ 0<z ∧ z≤G ∧ 0<w ∧ w<G ∧
  Junction.fields x G d false k (some a) z w ∧
  (¬ Junction.command x G A k none) ∧
  (∀j,0<j → j<a → ¬ Junction.command x G A k (some j)) ∧
  (∀j,0<j → j<z → ¬ Junction.select x G A k j) ∧
  (∀j,0<j → j<w → ¬ Junction.fee x G A k z j)

theorem choice (M : Machine) (i a : Nat) :
    some a=linePort M i ↔ ¬M.done i ∧ a=(Charged.line M i).a := by
  unfold linePort Machine.done Charged.line
  cases M.lookup i <;> simp

theorem active (h : Room M G) (g : Growing M) (l : ¬M.done i) :
    0<(Charged.line M i).a ∧ (Charged.line M i).a<G := by
  have t := (g i l).1
  have u := Balanced.fits h i
  rw [←(choice M i _).mpr ⟨l,rfl⟩] at u
  exact ⟨by omega,u⟩

theorem sampled (h : Room M G) (g : Growing M) (v : 2≤G) (f : repeatable x M G i) :
    scans x G M.d k a z w ↔
      ¬M.done i ∧ k=i ∧ a=(Charged.line M i).a ∧ z=Balanced.weight M i ∧ w=payment M i := by
  have r : Junction.Live x M G i false := f
  constructor
  · rintro ⟨_,a₁,z₁,z₂,_,w₁,y,_⟩
    obtain ⟨e,t,b,c⟩ := (Junction.decoded h v r
      (show bounded G (some a) from a₁) z₁ z₂ w₁).mp y
    obtain ⟨u,d⟩ := (choice M i a).mp t
    exact ⟨u,e,d,b,c⟩
  rintro ⟨l,k₁,b,c,d⟩
  subst k a z w
  have y : 0<Balanced.weight M i := by unfold Balanced.weight;omega
  have a₁ := active h g l
  have e := (h.2 i).2.1
  have u := (h.2 i).2.2
  have p := Junction.resumes f
  refine ⟨a₁.1,a₁.2,y,e,positive g l,u,
    (Junction.decoded h v r (show bounded G (some (Charged.line M i).a) from a₁.2) y e u).mpr
      ⟨rfl,(choice M i _).mpr ⟨l,rfl⟩,rfl,rfl⟩,?_,?_,?_,?_⟩
  · rw [Junction.instruction h p (show bounded G none from Balanced.positive h),
      eq_comm (a:=none),Balanced.optionData]
    exact l
  · intro j _ m
    rw [Junction.instruction h p (show bounded G (some j) from Nat.lt_trans m a₁.2),choice]
    exact fun b => Nat.ne_of_lt m b.2
  · intro j t m
    rw [Junction.charged h p t (Nat.le_trans (Nat.le_of_lt m) e)]
    exact Nat.ne_of_lt m
  intro j _ m
  rw [Junction.paid h p (Nat.lt_trans m u)]
  exact Nat.ne_of_lt m

end Spine

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
