import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortLoop

/-!
Local path rules without an index, date or distance test.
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

variable {x : Row} {p s e : Point} {G d : Nat}

/-- Walk along a single stride on highs. The probe carries no index. -/
inductive Trail (x : Row) (s : Point) : Point → Prop
  | start : Trail x s (0,0)
  | follow {p} : Trail x s p → tap x p=true → Trail x s (Flow.Paths.join p s)

def Turn (x : Row) (s p : Point) := Trail x s p ∧ tap x p=false

/-- In return mode a probe just repeats a fixed displacement. -/
inductive Ray (e s : Point) : Point → Prop
  | start : Ray e s e
  | follow {p} : Ray e s p → Ray e s (Flow.Paths.join p s)

theorem turned (f : Nat → Point) (z : f 0=(0,0)) (h : ∀k,f (k+1)=Flow.Paths.join (f k) s) :
    Turn x s p ↔ ∃k,Charged.First (fun t => tap x (f t)) k ∧ f k=p := by
  constructor
  · rintro ⟨r,b⟩
    have a : ∃k,(∀t<k,tap x (f t)=true) ∧ f k=p := by
      clear b
      induction r with
      | start => exact ⟨0,fun t l => False.elim (by omega),z⟩
      | @follow q _ a ih =>
        obtain ⟨k,w,e⟩ := ih
        refine ⟨k+1,?_,by rw [h,e]⟩
        intro t l
        by_cases u : t=k
        · rw [u,e];exact a
        exact w t (by omega)
    obtain ⟨k,l,e⟩ := a
    exact ⟨k,⟨by dsimp only;rw [e];exact b,l⟩,e⟩
  rintro ⟨k,⟨b,u⟩,a⟩
  subst p
  refine ⟨?_,b⟩
  clear b
  induction k with
  | zero => rw [z];exact .start
  | succ k ih =>
    rw [h]
    exact .follow (ih fun t l => u t (by omega)) (u k (Nat.lt_succ_self _))

theorem along (f : Nat → Point) (z : f 0=e) (h : ∀k,f (k+1)=Flow.Paths.join (f k) s) :
    Ray e s p ↔ ∃k,f k=p := by
  constructor
  · intro r
    induction r with
    | start => exact ⟨0,z⟩
    | follow _ ih =>
      obtain ⟨k,a⟩ := ih
      exact ⟨k+1,by rw [h,a]⟩
  rintro ⟨k,r⟩
  subst p
  induction k with
  | zero => rw [z];exact .start
  | succ k ih => rw [h];exact .follow ih

def dataStep (G d : Nat) := beat G 1 (Junction.pace G d)
def clockStep (G d : Nat) := beat G (2*d) (rate G d)

theorem dataTurn : Turn x (dataStep G d) p ↔
    ∃k,Junction.trigger x G d k ∧ Junction.mark G (Junction.pace G d) k=p :=
  turned _ (by simp [Junction.mark,beat,Tag.Return.Needle.stamp]) (fun k => by
    rw [Junction.mark,Junction.mark,dataStep,Balanced.sum,Nat.mul_succ])

theorem clockTurn : Turn x (clockStep G d) p ↔ ∃k,launch x G d k ∧ check G d k=p :=
  turned _ (motion G d 0 0).1 (fun k => (motion G d k 0).2.1)

theorem localOut (G d : Nat) : localStep (dataStep G d) ∧ localStep (clockStep G d) :=
  ⟨Balanced.localBeat ..,Balanced.localBeat ..⟩

end Escort

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
