import Rule30.BobbinRelayRailTwin0
import Rule30.BobbinRelayRailTwin1
import Rule30.BobbinRelayRailTwin2
import Rule30.BobbinRelayRailTwin3
import Rule30.BobbinRelayRailTwin4

/-! Exact gain at the inverse end of each two-sided counter record. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin
open RingScan Carry Shadow.Control Counter
set_option Elab.async false

theorem rear (i : Fin 5) {x : Tape} {n b : Nat} (h : At x n (Short.line b))
    (w : Window x n 2619 (word i)) :
    At x (n+2619) (Short.line (b+delta i)) := by
  have e : ∀ j : Fin 5,j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 := by decide
  rcases e i with rfl|rfl|rfl|rfl|rfl
  · exact Proof0.active h w
  · exact Proof1.active h w
  · exact Proof2.active h w
  · exact Proof3.active h w
  · exact Proof4.active h w

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin
