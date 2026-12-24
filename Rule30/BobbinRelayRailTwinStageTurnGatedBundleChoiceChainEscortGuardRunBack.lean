import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortGuardRunLine

/-!
Only the nonterminal continuation goes back to the reference. The same absolute line works through the entire run.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Escort.GuardRun
open Two.Residue (Machine)
open Balanced (scale beat)
open Flow.Paths (Point tap localStep)
open Spine (Growing)

variable {M : Machine} {d G i n : Nat} {x : Row} {p q : Point}

def Back (d : Nat) (p q : Point) :=
  Ray (Flow.Paths.join p (hop (Trigger.width d) d)) (retreat (Trigger.width d) d) q ∧
  Spine.On (Trigger.width d) q

def arrive (M : Machine) (i : Nat) :=
  place (Trigger.width M.d) M.d i (M.next i) (M.next i)

theorem options (p : 0<d) (i n : Nat) :
      Ray (Flow.Paths.join (testAt (Trigger.width d) d i n) (hop (Trigger.width d) d)) (retreat (Trigger.width d) d) q ↔
      ∃j,place (Trigger.width d) d i n (j+1)=q := by
  rw [first p (limit p) (Trigger.wide _)]
  exact along (fun j => place (Trigger.width d) d i n (j+1)) rfl
    (fun j => further _ _ _ _ _)

theorem returning (g : Fast M) (l : ¬M.done i) :
    Back M.d (strike M i) q ↔ q=arrive M i := by
  have y := (atWall g l).1
  rw [Back,strike,options M.pos]
  constructor
  · rintro ⟨⟨j,rfl⟩,t⟩
    rw [line M.pos (limit M.pos) (Trigger.wide _) y] at t
    rw [t]
    rfl
  rintro rfl
  have b := (Spine.rising g.1 l).1
  refine ⟨⟨M.next i-1,?_⟩,?_⟩
  · rw [Nat.sub_add_cancel (by omega)]
    rfl
  exact (line M.pos (limit M.pos) (Trigger.wide _) y).mpr rfl

theorem absolute (p q x₁ : Point) (l : Spine.On (Trigger.width d) p) :
    Back d q x₁ ↔
      Ray (Flow.Paths.join q (hop (Trigger.width d) d)) (retreat (Trigger.width d) d) x₁ ∧
      Spine.On (Trigger.width d) (Flow.Paths.join p x₁) := by
  rw [Back,Spine.shift l]

theorem again (h : Trigger.Supports M) (g : Fast M) (f : Live x M i)
    (l : ¬M.done i) :
    Live (Flow.Relay.move x (arrive M i)) M (M.next i) := by
  have c := (atWall g l).1
  have y := (Spine.rising g.1 l).1
  obtain ⟨e,v,t,rfl⟩ := f
  rw [arrive,place,Trigger.moves,←Tandem.shape]
  refine ⟨Nat.le_trans e (Nat.le_of_lt y),_,?_,rfl⟩
  rw [←phase c (Nat.le_of_lt y)]
  apply Trigger.fresh (capacity h i) t (Nat.le_add_right _ _)
  rw [Tandem.cycle,Nat.add_mul (Tandem.cost _)]
  have b := conservation M.pos (limit M.pos) i (M.next i) (M.next i)
  omega

end Escort.GuardRun

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
