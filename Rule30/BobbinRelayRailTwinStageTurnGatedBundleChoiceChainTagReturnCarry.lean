import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainTagReturnResume

/-!
Transfer both tag observations to an arbitrary admission on the
periodic stock. The starting patch is used only once.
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

variable {p : CTS.Program} {x : Row} {B G D L k : Nat}

theorem moved (x : Row) (B G D k : Nat) :
    gate (delayed x B) 0 G D k=gate x B G D k := by
  dsimp only [gate,tick]
  rw [later]
  congr 1 <;> omega

theorem along (x : Row) (B G k h a : Nat) :
    read (delayed x B) 0 G k h a=read x B G k h a := by
  dsimp only [read,date]
  rw [later]
  congr 1 <;> omega

theorem tagged (x : Row) (B G D k : Nat) :
    trigger (delayed x B) 0 G D k ↔ trigger x B G D k := by
  simp only [trigger,moved]

theorem relay {s : CTS.Config p} (v : Complete x B G L k s) :
    Complete (delayed x B) 0 G L k s := by
  refine ⟨v.first,?_,?_⟩
  · simpa only [halt,word,along] using v.second
  intro c u e
  simpa only [word,along] using v.suffix c u e

def Live (x : Row) (p : CTS.Program) (L : Nat) (r : Fin p.size) (b : Bool) (w : List Bool) :=
  Fresh x (program p L) (dividend (range p L) (radix p) (address (p:=p) r b w))

theorem visible {r : Fin p.size} {b : Bool} {w : List Bool}
    (a : Live x p L r b w) : trigger x 0 (range p L) (radix p) (address (p:=p) r b w) := by
  obtain ⟨f,n,C,h,rfl⟩ := a
  rw [←resumed h,tagged]
  exact found (legal _ _) (wide _) h

theorem readLive {r : Fin p.size} {b : Bool} {w : List Bool}
    (a : Live x p w.length r b w) :
    let G := range p w.length
    let y := CTS.next (p:=p) ⟨r,b::w⟩
    trigger x 0 G (radix p) (address (p:=p) r b w) ∧
    ∀k,trigger x 0 G (radix p) k → Complete x 0 G w.length k y := by
  refine ⟨visible a,?_⟩
  obtain ⟨f,n,C,h,rfl⟩ := a
  intro k z
  rw [←resumed h] at z ⊢
  apply relay
  exact (result (p:=p) r b w h).2 k ((tagged _ _ _ _ _).mp z)

end Return

end Tag

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
