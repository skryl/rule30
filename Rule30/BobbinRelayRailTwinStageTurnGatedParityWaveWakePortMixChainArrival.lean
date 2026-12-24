import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainZone

/-!
The newly reset AND is the first mixed result on its eastgoing characteristic.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

def head (o d : Int) (s : Nat) := intercept o (d+3) (s+5)

variable {X : Seeds} {o d : Int} {s t m : Nat} {f : Plan}

theorem earlier (z : Zone X o d t s)
    (w : ∀u v,rail (X u v) o (s+4) (d+1)=true)
    (v : Bool) (k : Nat) (l : k<s+5) :
    Rule30.run (X false v) k (↑k+head o d s)=Rule30.run (X true v) k (↑k+head o d s) := by
  by_cases q : k≤t
  · apply westCone (z v).2
    unfold head intercept
    omega
  by_cases e : k=s+4
  · subst k
    rw [show ↑(s+4 : Nat)+head o d s=o-↑(s+4 : Nat)+(d+1) by unfold head intercept;omega]
    exact (w false v).trans (w true v).symm
  obtain ⟨j,a⟩ := Nat.exists_eq_add_of_le (show t≤k by omega)
  have b := stays (z v).1 j (2*↑k+head o d s-o) (by unfold head intercept;omega)
  rw [←a,rail,rail,show o-↑k+(2*↑k+head o d s-o)=↑k+head o d s by omega] at b
  exact b

theorem arrival (z : Zone X o d t s)
    (w : ∀u v,rail (X u v) o (s+4) (d+1)=true)
    (h : Computes X o d s f m) :
    Common X (head o d s) ∧ Begin X (head o d s) (s+5) := by
  refine ⟨fun v i e => (z v).2 i (by unfold head intercept at *;omega),?_,?_⟩
  · intro k l
    apply top_free
    intro v p
    rw [sense,sense,edit,edit,show line (head o d s) 0=head o d s by unfold line;omega]
    exact earlier z w v k l
  have b (i j : Bool) (p : Tape) :
      sense X (head o d s) (fun _ => false) 0 (s+5) i j p=(i && j) := by
    rw [sense,edit,show ↑(s+5 : Nat)+line (head o d s) 0=o-↑(s+5 : Nat)+(d+3) by
      unfold line head intercept;omega]
    exact congrArg Block.y (h i j 0 (Nat.zero_le _))
  rw [score,top]
  simp only [b]
  rfl

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain
