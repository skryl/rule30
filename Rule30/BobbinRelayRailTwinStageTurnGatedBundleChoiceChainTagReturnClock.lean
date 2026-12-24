import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainTagReturnResume

/-!
The slot test, the end of the output word and the next origin are in
strict order, within the previous point's forward light cone. The
proof uses only the minimum radix and positive record size.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Tag

namespace Return
open Flow

variable {G D : Nat}

theorem firstLeg (g : 0<G) (d : 0<D) (k a : Nat) :
    let h := 2*D*(k/D)
    let t := tick 0 G D k
    let u := date 0 G k h (2*(a+1))
    let w := 45279*(G*k)
    let z := 45279*(G*(k+h))+23483*G
    t<u ∧ w<z ∧ z-w<2*(u-t) := by
  have q : k/D≤2*D*(k/D) := Nat.le_mul_of_pos_left _ (by omega)
  have r : 2*D*(k/D)≤G*(2*D*(k/D)) := Nat.le_mul_of_pos_left _ g
  dsimp only [tick,date]
  rw [Nat.mul_add G k]
  omega

theorem secondLeg (g : 0<G) (d : 2≤D) (k a s : Nat) :
    let h := 2*D*(k/D)
    let t := date 0 G k h (2*(a+1))
    let u := wake G D k a s
    let w := 45279*(G*(k+h))+23483*G
    let z := westward G D k a
    t<u ∧ w<z ∧ z-w<2*(u-t) := by
  have j : 2*D*(k/D)≤2*k := by
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_div_le k D)
  have p : 4*(k+a+6)≤turns D k a := Nat.mul_le_mul_right _ (by omega)
  have q := Nat.mul_le_mul_left G p
  rw [←Nat.mul_assoc G, Nat.mul_comm G 4,Nat.mul_assoc,Nat.mul_add G (k+a),Nat.mul_add G k] at q
  have r := Nat.mul_le_mul_left G j
  rw [←Nat.mul_assoc G 2 k,Nat.mul_comm G 2,Nat.mul_assoc 2 G k] at r
  have l : a≤G*a := Nat.le_mul_of_pos_left _ g
  dsimp only [date,wake,westward]
  rw [Nat.mul_add G k]
  omega

end Return

end Tag

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
