import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainFlowEdgeSamples

/-! Recentring the translating boundary at a contact point. A whole-number change of periods plus a pulse delay changes only the temporal phase. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Flow
open RingScan Carry Shadow.Control Counter Growth Orbit Divide
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

namespace Relay
open Paths Two.Residue

namespace Edge

theorem shiftMany (d i n : Nat) (t w : Int) :
    bit d i (t+T d*↑n) (w+W d*P d*↑n)=bit d i t w := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Int.natCast_succ,Int.mul_add,Int.mul_one,Int.mul_add,Int.mul_one,
        ←Int.add_assoc,←Int.add_assoc,shift,ih]

theorem changePhase {i j n k : Nat} (e : k+j=i+n) (d : Nat) (t w : Int) :
    bit d i (t+K d*(P d*↑n)+15*↑k) (w+W d*(P d*↑n))=bit d j t w := by
  have a : t+K d*(P d*↑n)+15*↑k=t+15*↑k-15*↑n+T d*↑n := by
    rw [T,Int.add_mul,Int.mul_assoc];omega
  rw [a,←Int.mul_assoc (W d),shiftMany]
  have b : t+15*↑k-15*↑n=t-15*↑j+15*↑i := by omega
  rw [b,inputPhase]
  have s := inputPhase d j (t-15*↑j) w
  rw [show t-15*↑j+15*↑j=t by omega] at s
  exact s.symm

def movePoint (o : Point → Bool) (p : Point) : Point → Bool :=
  fun q => o (Paths.join p q)

theorem moving {i j n k : Nat} (e : k+j=i+n) (d : Nat) :
    movePoint (atPoint d i) (stamp d ((d+1)*n) k)=atPoint d j := by
  funext q
  dsimp only [movePoint,atPoint,Paths.join,stamp]
  have u : (↑(cost d*((d+1)*n)+15*k+q.1:Nat) : Int)=
      ↑q.1+K d*(P d*↑n)+15*↑k := by
    simp only [K,P,Int.ofNat_add,Int.ofNat_mul]
    omega
  have v : (↑(Paths.width d*((d+1)*n)+q.2:Nat) : Int)=
      ↑q.2+W d*(P d*↑n) := by
    simp only [W,P,Int.ofNat_add,Int.ofNat_mul]
    omega
  rw [u,v,changePhase e]

theorem location (d s k : Nat) :
    (elapsed (constant d) s+15*k,distance (constant d) s)=stamp d s k := by
  rw [(motion _ _).1,(motion _ _).2]
  have u : 15*rate d=cost d := by unfold rate cost;omega
  have v : size d=Paths.width d := by unfold size Paths.width span;omega
  rw [u,v]
  rfl

theorem newPhase {d i a b z : Nat} {y : Row} {p : Point}
    (h : 0<d) (g : admits y d i) (v : transit y d a b z p) :
    movePoint (atPoint d i) p=atPoint d (a*(i/d)+b) := by
  obtain ⟨rfl,rfl⟩ := (visits h g).mp v
  rw [waitFor,shiftBy,location,rounds,boundary h i,
    Nat.mul_left_comm (a+1),←Nat.mul_add]
  exact moving (paidBalance h i a b) d

end Edge

end Relay

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Flow
