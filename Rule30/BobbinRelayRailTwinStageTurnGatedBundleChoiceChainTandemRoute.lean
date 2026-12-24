import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainTandemPay

/-!
Controlled returns with no fixed line, meeting or index-equality test.
The two translated rows are always views at the same physical time.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Tandem
open Two.Residue (Machine)
open Balanced (Room bank scale beat linePort bounded payment Active)
open Flow.Paths (Point tap localStep)
open Junction (repeatable invoice)
open Spine (Growing)

variable {M : Machine} {G i : Nat} {x y : Row} {b : Bool} {p q : Point}

/-- The first low in one sensor starts the bounded serial read. A
second physical low on the other sensor ends the return phase. No
predicate in this policy tests a coincidence, a position or a date. -/
def route (x y : Row) (G d : Nat) (b : Bool) (p q : Point) :=
  ∃ k a z w t,
    let c := Spine.offset d z w
    opening x G d k ∧ read (Flow.Relay.move x (out G d k)) G a z w ∧
    0<c ∧ c<cycle G ∧ report y G d b a c k t ∧
    p=main G d a c k t ∧ q=side G d b a c k t

def home (M : Machine) (G i : Nat) :=
  main G M.d (Charged.line M i).a (Spine.gain M i) i i
def mirror (M : Machine) (G i : Nat) (b : Bool) :=
  side G M.d b (Charged.line M i).a (Spine.gain M i) i i

theorem result (h : Room M G) (g : Growing M) (v : 2≤G) (f : Live x y M G i b) :
    route x y G M.d b p q ↔ ¬M.done i ∧ p=home M G i ∧ q=mirror M G i b := by
  constructor
  · rintro ⟨k,a,z,w,t,u,r,_,_,e,y₁,y₂⟩
    have k₁ := (located h f.1).mp u
    subst k
    obtain ⟨l,a₁,z₁,w₁⟩ := (branch h g v f.1).mp r
    have t₁ := (observed h f _ _).mp e
    subst a z w t
    exact ⟨l,y₁,y₂⟩
  rintro ⟨l,rfl,rfl⟩
  exact ⟨i,(Charged.line M i).a,Balanced.weight M i,payment M i,i,
    (located h f.1).mpr rfl,(branch h g v f.1).mpr ⟨l,rfl,rfl,rfl⟩,(g i l).2,
    offsetBound h i,(observed h f _ _).mpr rfl,rfl,rfl⟩

theorem returns (h : Room M G) (g : Growing M) (v : 2≤G) (f : Live x y M G i b)
    (r : route x y G M.d b p q) :
    0<p.1 ∧ p.1=q.1 ∧
    Live (Flow.Relay.move x p) (Flow.Relay.move y q) M G (M.next i) false := by
  obtain ⟨l,rfl,rfl⟩ := (result h g v f).mp r
  have e := compiled g l
  let a := (Charged.line M i).a
  let c := Spine.gain M i
  have p₁ := mainPay v M.pos e
  have p₂ := sidePay v M.d a c i b
  have u := (charge M.pos e G).2
  refine ⟨?_,rfl,restore h f.1 (mainCost h v e) p₁ (full M.pos ..),?_⟩
  · have z := M.pos
    have k := (cover v M.d (residue G M.d a c i)).1
    have y := (delay v M.d (residue G M.d a c i)).1
    have t := Nat.mul_pos (show 0<cost G by unfold cost;omega)
      (Nat.lt_of_lt_of_le z k)
    change 0<15*finish G M.d a c i i
    rw [finish]
    omega
  change Active _ M G (M.d*phase G (M.next i))
  rw [←u]
  exact restore h f.2 (sideCost v M.d a c i b) p₂ (reaches M.pos ..)

end Tandem

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
