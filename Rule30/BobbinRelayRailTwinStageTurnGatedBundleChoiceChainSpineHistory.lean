import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainSpineFixed

/-!
Every visited origin is on the single global line at the exact scaled
increase in the argument since initialization.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Spine
open Two.Residue (Machine)
open Balanced (Room bank scale beat linePort bounded payment)
open Flow.Paths (Point tap localStep)
open Junction (repeatable invoice)

variable {M : Machine} {x : Row} {G i n : Nat} {p q : Point}

inductive Visit (x : Row) (G d : Nat) : Nat → Point → Prop
  | first : Visit x G d 0 (0,0)
  | next {k p q} : Visit x G d k p → route x G d p q → Visit x G d (k+1) q

theorem extend (M : Machine) (i n : Nat) :
    iterateSource M.next i (n+1)=M.next (iterateSource M.next i n) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => exact ih _

theorem add (G r z : Nat) :
    Flow.Paths.join (beam G r) (beam G z)=beam G (r+z) := by
  rw [beam,beam,beam,Balanced.sum,Nat.mul_add]

theorem history (h : Room M G) (g : Growing M) (v : 2≤G)
    (r : Visit (rowAt M G i) G M.d n p) :
    let j := iterateSource M.next i n
    Live (rowAt M G i) M G j p ∧ i+n≤j ∧ p=beam G (M.d*(j-i)) := by
  induction r with
  | first =>
    refine ⟨initial M G i,Nat.le_refl _,?_⟩
    simp [iterateSource,beam,beat,Tag.Return.Needle.stamp]
  | @next k p q r s ih =>
    obtain ⟨f,u,e⟩ := ih
    obtain ⟨j,b⟩ := (result h g v f).mp s
    have a := (rising g j).1
    dsimp only
    rw [extend]
    refine ⟨(returned h g v f s).2,by omega,?_⟩
    rw [b,e,add,travel,←Nat.mul_add]
    exact congrArg (fun y => beam G (M.d*y)) (by omega)

theorem continuation (h : Room M G) (g : Growing M) (v : 2≤G)
    (r : Visit (rowAt M G i) G M.d n p)
    (l : ¬M.done (iterateSource M.next i n)) :
    ∃q, route (rowAt M G i) G M.d p q ∧ Visit (rowAt M G i) G M.d (n+1) q := by
  have e := (result h g v (history h g v r).1).mpr ⟨l,rfl⟩
  exact ⟨_,e,.next r e⟩

end Spine

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
