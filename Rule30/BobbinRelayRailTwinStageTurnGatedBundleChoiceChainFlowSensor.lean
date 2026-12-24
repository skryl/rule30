import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainFlowPaths

/-! A gate path reads a low. A second segment reads through the first high. From there a bounded offset depending on z alone lands on the follower's first point. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Flow
open RingScan Carry Shadow.Control Counter Growth Orbit Divide
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

namespace Paths

def tap (y : Row) (p : Point) := Rule30.run y p.1 (↑p.1+408-↑p.2)
def gate (d r : Nat) := stamp d r r
def lag (d r z : Nat) := join (stamp d (r+z) r) (780,1120)

theorem gateStep (d r : Nat) : gate d (r+1)=join (gate d r) (stamp d 1 1) := by
  rw [gate,gate,plus]

theorem lagZero (d r : Nat) : lag d r 0=join (gate d r) (780,1120) := rfl

theorem lagStep (d r z : Nat) : lag d r (z+1)=join (lag d r z) (stamp d 1 0) := by
  have h : stamp d (r+(z+1)) r=join (stamp d (r+z) r) (stamp d 1 0) := by
    rw [plus];rfl
  rw [lag,lag,h]
  simp only [join,Prod.mk.injEq]
  exact ⟨by omega,by omega⟩

theorem gateRead (y : Row) (d r : Nat) : tap y (gate d r)=event y d r := by
  dsimp only [tap,gate,event,date,place,stamp,cost,width]
  simp only [Nat.add_mul,Nat.mul_assoc]
  exact congr (congrArg (Rule30.run y) (by omega)) (by omega)

theorem lagRead (y : Row) (d r z : Nat) : tap y (lag d r z)=lagBit y d r z := by
  dsimp only [tap,lag,lagBit,date,place,stamp,join,cost,width]
  simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc]
  exact congr (congrArg (Rule30.run y) (by omega)) (by omega)

def hop (d z : Nat) : Point :=
  (cost d*(d+1-z)+15-780,width d*(d+1-z)-1120)

theorem enough {d z : Nat} (e : z<d) :
    780≤cost d*(d+1-z) ∧ 1120≤width d*(d+1-z) := by
  have l := Nat.mul_le_mul_left (cost d) (show 1≤d+1-z by omega)
  have r := Nat.mul_le_mul_left (width d) (show 1≤d+1-z by omega)
  rw [Nat.mul_one] at l r
  have g : 780≤cost d := by unfold cost;omega
  have v : 1120≤width d := by unfold width;omega
  omega

theorem hopOK {d z : Nat} (e : z<d) : localStep (hop d z) := by
  have g := enough e
  have m := Nat.mul_le_mul_right (d+1-z) (show width d+440≤2*cost d by unfold width cost;omega)
  rw [Nat.add_mul,Nat.mul_assoc] at m
  dsimp only [localStep,hop]
  omega

theorem launch {d z : Nat} (e : z<d) (r : Nat) :
    join (lag d r z) (hop d z)=follower d r 0 := by
  obtain ⟨u,v⟩ := enough e
  have q (k : Nat) : k*(r+z)+k*(d+1-z)=k*(r+(d+1)+0) := by
    rw [←Nat.mul_add,show r+z+(d+1-z)=r+(d+1)+0 by omega]
  have h := q (cost d)
  have w := q (width d)
  dsimp only [join,lag,hop,follower,stamp]
  exact Prod.ext (by dsimp only;omega) (by dsimp only;omega)

end Paths

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Flow
