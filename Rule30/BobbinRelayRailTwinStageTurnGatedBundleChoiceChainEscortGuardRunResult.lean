import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortGuardRunImpact

/-!
At the first pair which differs from 11, the low on the near site means stop and the low on the far site means proceed. The queried status is that of the next state.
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

variable {M : Machine} {x : Row} {i j : Nat}

def Fast (M : Machine) :=
  Growing M ∧ ∀i,¬M.done i → (Charged.line M i).a<(Charged.line M i).b

def strike (M : Machine) (i : Nat) := testAt (Trigger.width M.d) M.d i (M.next i)
def path (M : Machine) (i j : Nat) :=
  scan (Trigger.width M.d) M.d (i%M.d) (Charged.line M i).b (Charged.line M i).a j

theorem fast {m : Nat} (u : Two.Ray.Table m) : Fast (Spine.compile u) :=
  ⟨Spine.growing u,fun i l => (Spine.width u i l).2.2.1⟩

theorem route (g : Fast M) (l : ¬M.done i) :
    Clear M.d (i%M.d) (Charged.line M i).b ∧ Clear M.d M.d (Charged.line M i).a := by
  have a := (g.1 i l).1
  have b := g.2 i l
  exact ⟨clear (Nat.le_of_lt (Nat.mod_lt i M.pos)) (by omega),clear (Nat.le_refl _) a⟩

theorem atEnd (l : ¬M.done i) : path M i (i/M.d)=strike M i := by
  rw [path,scan,Nat.mod_add_div,strike,Launch.value l,Nat.add_comm (Charged.line M i).b]

theorem before (h : Trigger.Supports M) (g : Fast M) (f : Live x M i)
    (l : ¬M.done i) (u : j<i/M.d) : guard x (path M i j)=(true,true) := by
  have t := route g l
  have b := Nat.mul_lt_mul_of_pos_left u M.pos
  have e := Nat.mod_add_div i M.d
  rw [path,scan,reports h f (multiple t.1 t.2 j) (by omega),if_neg (by omega)]

theorem atWall (g : Fast M) (l : ¬M.done i) :
    Clear M.d i (M.next i) ∧ (M.d+1)*i≤M.d*M.next i := by
  have t := route g l
  have b := multiple t.1 t.2 (i/M.d)
  rw [Nat.mod_add_div,Nat.add_comm (Charged.line M i).b,←Launch.value l] at b
  have e := (Spine.rising g.1 l).2
  rw [Nat.add_mul,Nat.one_mul]
  exact ⟨b,by omega⟩

theorem hit (h : Trigger.Supports M) (g : Fast M) (f : Live x M i)
    (l : ¬M.done i) :
    let b := Trigger.card M (M.next i)==0
    guard x (strike M i)=(!b,b) := by
  obtain ⟨a,c⟩ := atWall g l
  dsimp only
  rw [strike,reports h f a (Nat.le_refl _),if_pos rfl,settled a c,status]
  cases Trigger.card M (M.next i)==0 <;> rfl

theorem decision (h : Trigger.Supports M) (g : Fast M) (f : Live x M i)
    (l : ¬M.done i) :
    (guard x (strike M i)=(false,true) ↔ M.done (M.next i)) ∧
    (guard x (strike M i)=(true,false) ↔ ¬M.done (M.next i)) := by
  rw [hit h g f l,←Trigger.zero]
  by_cases e : Trigger.card M (M.next i)=0
  · simp [e]
  simp [e]

end Escort.GuardRun

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
