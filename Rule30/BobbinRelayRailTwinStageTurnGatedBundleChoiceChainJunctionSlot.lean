import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainJunction

/-!
Shared position and front balance for two distinct physical guard tests.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Junction
open Two.Residue (Machine)
open Balanced (Room bank scale beat linePort bounded channels weight payment)
open Flow.Paths (Point tap localStep)

open Tag.Return.Needle (stamp)
open Charged.Dual.Collision (slotAt)

variable {M : Machine} {x : Row} {G A i s v w a y j : Nat} {u : Flow.Program}

def Direct (M : Machine) (G i s v w : Nat) :=
  Balanced.Ready (bank M G) (Balanced.arm G i s) (scale G*i+v) (G*(4*i)+G*s) ∧
    Balanced.Slot (bank M G) (Balanced.arm G i s) G (Balanced.direct G w) ∧ w<G

def sample (G i s a : Nat) := Balanced.arm G i s+(G+1+a)
def date (A i v a : Nat) := A*i+v+a+2
def guardAt (G A i s v a : Nat) :=
  Flow.Paths.join (mark G A i)
    (Flow.Paths.join (stamp G s v) (15990*G+14865*a+15660,23483*G+21796*a+22916))

theorem partialSlot (d : Direct M G i s v w) (l : a<G) :
    let r := sample G i s a
    let b := bank M G
    Flow.state b 0 r=w-a ∧
    Flow.earned b 0 r=scale G*i+v+(max w a+1) ∧
    Tag.Return.fuel b r=G*(4*i)+G*s+G := by
  have t := d.2.2
  have e := Balanced.partialDirect d.1 d.2.1 (G+1+a) (by omega)
  dsimp only [sample]
  rw [e.1,e.2.1,e.2.2]
  simp only [Tag.Return.left,Tag.Return.paid,Tag.Return.cost,if_neg (show ¬G+1+a≤w by omega)]
  by_cases q : a<w
  · rw [Nat.max_eq_left (by omega),if_pos (by omega)]
    exact ⟨by omega,by omega,trivial⟩
  rw [Nat.max_eq_right (by omega),if_neg (by omega)]
  exact ⟨by omega,by omega,trivial⟩

theorem counts (t : aligned u M G A i y j) (d : Direct M G i s v w) (l : a<G) :
    let r := sample G i s a
    Flow.state u j r=w-a ∧
    y+Flow.earned u j r=A*i+v+(max w a+1) ∧
    Tag.Return.fuel u r=G*(4*i)+G*s+G := by
  obtain ⟨e,f,m,_⟩ := t (sample G i s a) (by unfold sample Balanced.arm;omega)
  obtain ⟨a₁,a₂,a₃⟩ := partialSlot d l
  exact ⟨e.trans a₁,by omega,m.trans a₃⟩

theorem position (t : aligned u M G A i y j) (d : Direct M G i s v w) (l : a<G) :
    guardAt G A i s v a=slotAt u (sample G i s a) (date A i v a) := by
  have e := (counts t d l).2.2
  dsimp only [guardAt,mark,beat,stamp,Flow.Paths.join,slotAt,date]
  rw [(Tag.Return.motion ..).1,(Tag.Return.motion ..).2,e]
  dsimp only [sample,Balanced.arm,Balanced.base]
  rw [Nat.add_mul G G,Nat.add_mul G G]
  apply Prod.ext <;> dsimp <;> omega

end Junction

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
