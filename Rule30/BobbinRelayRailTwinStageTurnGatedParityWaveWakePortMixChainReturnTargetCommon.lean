import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnTargetSeries

/-!
All initial cells preparing the operand stream agree across the two debit alternatives.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

variable {x y : Row} {o d H K : Int} {t : Nat} {b c : Bool}

theorem joinWest (a : Boundary x y H t) (p : ∀i<K,x i=y i) (z : Row) :
    ∀i<K,splice x H t z i=splice y H t z i := by
  intro i l
  by_cases u : i<H
  · exact commonWest a (fun _ _ => rfl) i u
  rw [untouched _ _ _ _ _ (by omega),untouched _ _ _ _ _ (by omega),p _ l]

theorem issueWest (a : Boundary x y (intercept o d t) t) (p : ∀i<K,x i=y i)
    (f : Feed) (k : Nat) :
    ∀i<K,issue x o d t f k i=issue y o d t f k i := by
  induction k with
  | zero => exact p
  | succ k ih =>
    rw [issue,issue]
    exact joinWest (covered a f k) ih _

theorem stageWest (h : block x o d t=home b) (g : block y o d t=home c)
    (a : Boundary x y (intercept o d t) t) (p : ∀i<K,x i=y i)
    (w : Nat → Bool) (k : Nat) :
    ∀i<K,stages x o d t w k i=stages y o d t w k i := by
  induction k with
  | zero => exact p
  | succ k ih =>
    rw [stages,stages]
    have v := boundaries h g a w k
    exact joinWest (covered v (arm (w k)) 21) (issueWest v ih _ _) _

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target
