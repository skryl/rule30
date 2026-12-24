import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainFlowAffine

/-! Two external trajectories in time and east light-ray coordinates. Contact is tested only at the specified phase of each trajectory. The basis is injective, so the contact is unique. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Flow
open RingScan Carry Shadow.Control Counter Growth Orbit Divide
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

namespace Paths

abbrev Point := Nat × Nat

def join (p q : Point) : Point := (p.1+q.1,p.2+q.2)
def cost (d : Nat) := 14850+1140*d
def width (d : Nat) := 21796+1687*d
def stamp (d s k : Nat) : Point := (cost d*s+15*k,width d*s)
def localStep (p : Point) := p.2≤2*p.1

theorem stepOK (d s k : Nat) : localStep (stamp d s k) := by
  have e := Nat.mul_le_mul_right s (show width d≤2*cost d by unfold width cost;omega)
  rw [Nat.mul_assoc] at e
  unfold localStep stamp
  dsimp only
  omega

theorem invert {d s k u v : Nat} : stamp d s k=stamp d u v ↔ s=u ∧ k=v := by
  constructor
  · intro h
    have g := congrArg Prod.snd h
    change width d*s=width d*u at g
    have e := Nat.eq_of_mul_eq_mul_left (show 0<width d by unfold width;omega) g
    subst u
    have j := congrArg Prod.fst h
    change cost d*s+15*k=cost d*s+15*v at j
    exact ⟨rfl,by omega⟩
  rintro ⟨rfl,rfl⟩
  rfl

theorem plus (d s k u v : Nat) :
    join (stamp d s k) (stamp d u v)=stamp d (s+u) (k+v) := by
  simp only [join,stamp,Nat.mul_add,Prod.mk.injEq]
  exact ⟨by omega,trivial⟩

def marker (d a m : Nat) := stamp d ((a+1)*m+(d+1)) (m+1)
def follower (d r n : Nat) := stamp d (r+(d+1)+n) (r+1)

theorem markStep (d a m : Nat) :
    marker d a (m+1)=join (marker d a m) (stamp d (a+1) 1) := by
  rw [marker,marker,plus,Nat.mul_succ]
  congr 1;omega

theorem followStep (d r n : Nat) :
    follower d r (n+1)=join (follower d r n) (stamp d 1 0) := by
  rw [follower,follower,plus]
  congr 1

theorem contact {d a m r n : Nat} :
    marker d a m=follower d r n ↔ m=r ∧ n=a*r := by
  rw [marker,follower,invert,Nat.succ_mul]
  constructor
  · rintro ⟨e,k⟩
    have g : m=r := by omega
    subst m
    exact ⟨rfl,by omega⟩
  rintro ⟨rfl,rfl⟩
  exact ⟨by omega,rfl⟩

end Paths

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Flow
