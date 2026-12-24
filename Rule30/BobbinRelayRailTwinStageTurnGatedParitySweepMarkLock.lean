import Rule30.BobbinRelayRailTwinStageTurnGatedParitySweepMarkGuide

/-!
Exact early acquisition and indefinite eastward tracking of the marked five-site block.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Sweep.Mark
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

variable {x : Row} {F t w i : Nat}

theorem arriving (h : Base x) (e : ray w≤F) :
    guide (change x F) (sight w)=(shift (sight w),.search (age (sight w))) := by
  induction w with
  | zero => exact atLaunch _ _ (by decide)
  | succ w ih =>
    have l : ray w+4<F := by unfold ray at *;omega
    have p := prior h w l
    unfold field at p
    rw [show sight (w+1)=sight w+1 by unfold sight;omega,
        guide,ih (by omega)]
    dsimp only
    rw [search,p]
    exact Prod.ext (by dsimp only;unfold shift;omega) rfl

theorem lock (h : Base x) (w : Nat) (l : i<5) :
    guide (change x (ray w+i)) (sight w+1)=(site (sight w+1) (ray w),.carry (slot i)) := by
  have g := take h w l
  unfold field at g
  rw [guide,arriving h (by omega)]
  dsimp only
  rw [search,g]
  exact Prod.ext (by dsimp only;rw [origin];unfold site;omega) rfl

theorem follow (h : Base x) (l : i<5) (e : sight w<t) :
    guide (change x (ray w+i)) t=(site t (ray w),.carry (slot i)) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (show sight w+1≤t by omega)
  induction d with
  | zero => exact lock h w l
  | succ d ih =>
    rw [←Nat.add_assoc,guide,ih (by omega)]
    exact Prod.ext (by dsimp only [steer];unfold site;omega) rfl

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Sweep.Mark
