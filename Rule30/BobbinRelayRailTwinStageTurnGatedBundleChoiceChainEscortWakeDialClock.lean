import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortWakeDialHead

/-!
The two low-order register readouts are period-four and period-eight clocks, observed at offsets three and four from the moving edge.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Escort.Wake
open Two.Residue (Machine)
open Balanced (Room bank scale beat linePort bounded payment Active)
open Flow.Paths (Point tap localStep)
open Junction (repeatable invoice)
open Spine (Growing)

namespace Dial

variable {x : Row} {e : Int} {u : Nat}

private theorem loop : ∀k : Fin 5,RingScan.steps seed 8 k=seed k := by decide +kernel

theorem reduce (k : Nat) (l : k<5) (t : Nat) :
    RingScan.steps seed t k=RingScan.steps seed (t%8) k := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases a : t<8
    · rw [Nat.mod_eq_of_lt a]
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt a)
    rw [RingScan.steps_add,Nat.add_mod_left]
    exact (through (n:=5) (fun i v => loop ⟨i,v⟩) j k l).trans (ih j (by omega))

def third (t : Nat) := decide (2≤t%4)
def fourth (t : Nat) := decide (t%8=2 ∨ t%8=4 ∨ t%8=5 ∨ t%8=7)

theorem clock (h : Header x e u) (t : Nat) :
    ray x (e-3) t=third (u+t) ∧ ray x (e-4) t=fourth (u+t) := by
  have table : ∀v : Fin 8,RingScan.steps seed v 3=third v ∧ RingScan.steps seed v 4=fourth v :=
    by decide +kernel
  have y := table ⟨(u+t)%8,by omega⟩
  rw [show (3:Int)=↑(3:Nat) from rfl,show (4:Int)=↑(4:Nat) from rfl,
    rays h _ _ (by decide),rays h _ _ (by decide),reduce _ (by decide),reduce 4 (by decide)]
  refine ⟨y.1.trans ?_,y.2.trans ?_⟩
  · unfold third
    exact congrArg (fun v => decide (2≤v)) (by dsimp only;omega)
  unfold fourth
  dsimp only
  rw [Nat.mod_mod]

theorem shifted (h : Header x e u) (t n : Nat) :
    (ray x (e-3) (t+2*n)=ray x (e-3) t ↔ n%2=0) ∧
    (ray x (e-4) (t+4*n)=ray x (e-4) t ↔ n%2=0) := by
  rw [(clock h _).1,(clock h t).1,(clock h _).2,(clock h t).2]
  simp only [third,fourth,decide_eq_decide]
  constructor <;> omega

end Dial

end Escort.Wake

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
