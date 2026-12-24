import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainTagReturn

/-!
Full and half slots have fixed sizes. Their concatenation is genuinely
periodic to the west. Neither the selected index nor any input bit
appears in the stock.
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

variable {G M : Nat} {g : Bank}

theorem boundary (h : ∀s<M,g s<G) (p : 0<M) (k : Nat) :
    let u := punch G M g
    let r := start G k
    Flow.elapsed u r=30840*(G*k) ∧ Flow.distance u r=45279*(G*k) := by
  obtain ⟨_,_,e⟩ := every h p k
  dsimp only
  rw [(motion _ _).1,(motion _ _).2,e,start,Nat.add_mul]
  constructor <;> omega

theorem center (h : ∀s<M,g s<G) (p : 0<M) (k : Nat) :
    let u := punch G M g
    let r := start G k+G
    Flow.elapsed u r=30840*(G*k)+15990*G ∧ Flow.distance u r=45279*(G*k)+23483*G := by
  obtain ⟨_,_,e⟩ := middle h p k
  dsimp only
  rw [(motion _ _).1,(motion _ _).2,e,start,Nat.add_mul]
  constructor <;> omega

theorem repeats (v : 0<G) (M : Nat) (g : Bank) :
    Flow.after (punch G M g) (start G M)=punch G M g := by
  funext k
  dsimp only [Flow.after,punch,start]
  rw [Nat.add_mul_mod_self_left,Nat.add_mul_div_left _ _ (by omega),Nat.add_mod_right]

def period (G M : Nat) := 45279*(G*M)

theorem periodic (h : ∀s<M,g s<G) (p : 0<M) (z : Nat) :
    film (punch G M g) 0 (period G M+z)=film (punch G M g) 0 z := by
  have t := Flow.tailAt (punch G M g) 0 (start G M)
  have v := h 0 p
  rw [(boundary h p M).2,(every h p M).1,repeats (by omega)] at t
  exact congrFun t z

theorem existsPeriod (h : ∀s<M,g s<G) (p : 0<M) :
    0<period G M := Nat.mul_pos (by decide) (Nat.mul_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) (h 0 p)) p)

end Return

end Tag

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
