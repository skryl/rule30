import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainBalancedSwitchLoop
import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainJointPatch

/-!
Bypass an arbitrary number of complete frame slots with a positive rear.
The prefix is fixed filler, independent of all program rows.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Dispatch
open Two.Residue (Machine)
open Balanced (Room bank scale beat sampleStage linePort bounded wire channels)

variable {M : Machine} {G i k s : Nat}

def blank : Machine := ⟨1,by decide,fun _ => some ⟨0,0⟩⟩

def charge (G : Nat) := G+2

def script (M : Machine) (G i : Nat) : Flow.Program :=
  fun s => if s<Balanced.base G i then bank blank G s else bank M G s

def start (M : Machine) (G i : Nat) := Joint.start (script M G i) (charge G*i) (Balanced.base G i)

theorem enough (g : 2≤G) : Room blank G := by
  refine ⟨show 1≤G by omega,fun _ => ?_⟩
  change 1<G ∧ 0*_+1≤G ∧ 0<G
  rw [Nat.zero_mul];omega

theorem early (u : Flow.Program) (l : s≤k) :
    Flow.state u k s=k-s ∧ Flow.earned u k s=0 := by
  simpa only [Nat.zero_add,Flow.state,Flow.earned] using And.intro
    (Flow.untilZero u k 0 s l) (Joint.holds (u:=u) (s:=0) (j:=k) l)

theorem before (M : Machine) (l : s≤Balanced.base G i) :
    Tag.Return.fuel (script M G i) s=Tag.Return.fuel (bank blank G) s := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [Tag.Return.fuel,Tag.Return.fuel,ih (by omega)]
    exact congrArg (_+·) (if_pos (show s<Balanced.base G i by omega))

/-- The occupied rear bypasses every prefix preset. From the boundary
onward the rear is identical to the periodic program's rear. -/
theorem aligned (h : Room M G) (g : 2≤G) (l : Balanced.base G i≤s) :
    let u := script M G i
    let j := Balanced.base G i
    Flow.state u j s=Flow.state (bank M G) 0 s ∧
    Flow.earned u j s+scale G*i=Flow.earned (bank M G) 0 s ∧
    Tag.Return.fuel u s=Tag.Return.fuel (bank M G) s := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le l
  clear l
  dsimp only
  induction k with
  | zero =>
    have z := early (script M G i) (Nat.le_refl (Balanced.base G i))
    have p := Balanced.complete h i
    rw [Nat.add_zero,z.1,z.2,p.1,p.2.1,before M (Nat.le_refl _),
      (Balanced.complete (enough g) i).2.2,p.2.2]
    simp only [Nat.sub_self,Nat.zero_add,and_self]
  | succ k ih =>
    have t : script M G i (Balanced.base G i+k)=bank M G (Balanced.base G i+k) :=
      if_neg (by omega)
    rw [←Nat.add_assoc,Flow.state,Flow.state,Flow.earned,Flow.earned,Tag.Return.fuel,Tag.Return.fuel,
      t,ih.1,←ih.2.1,ih.2.2]
    exact ⟨rfl,by unfold credit;omega,rfl⟩

theorem past (M : Machine) (l : Balanced.base G i≤s) :
    Flow.after (script M G i) s=Flow.after (bank M G) s := by
  funext k
  exact if_neg (show ¬k+s<Balanced.base G i by omega)

end Dispatch

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
