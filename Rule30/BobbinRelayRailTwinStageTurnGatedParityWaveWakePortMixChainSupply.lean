import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainFeed

/-!
The complete finite feed is present on the autonomous orbit.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

theorem extended (x : Row) (o d : Int) (s k : Nat) (z p : Tape) (a b : Bool)
    {j : Nat} (l : j<k) :
    let H := intercept o d s
    wire (edit x H (setBit z k a) (setBit p k b) (k+1)) o d (s+j)=
      wire (edit x H z p k) o d (s+j) := by
  intro H
  have q : edit x H (setBit z k a) (setBit p k b) k=edit x H z p k :=
    samePrefix _ _ (fun i g => by simp only [setBit,if_neg (show i≠k by omega)])
      (fun i g => by simp only [setBit,if_neg (show i≠k by omega)])
  have u := stable x H (setBit z k a) (setBit p k b) (Nat.le_succ k) (s+j)
  rw [q] at u
  unfold wire rail
  rw [u _ (by unfold line H intercept;omega),u _ (by unfold line H intercept;omega)]

theorem emits (x : Row) (o d : Int) (s : Nat) (f : Feed) (k : Nat) :
    Delivers (program x o d s f k) o d s f k := by
  induction k with
  | zero => intro j l;omega
  | succ k ih =>
    intro j l
    dsimp only [program,supply]
    rcases Nat.eq_or_lt_of_le (show j≤k by omega) with rfl|e
    · exact requested _ _ _ _ _ _ _ _
    rw [extended _ _ _ _ _ _ _ _ _ e]
    exact ih j e

theorem untouched (x : Row) (H : Int) (z p : Tape) (k t : Nat) (q : Int)
    (a : ↑t+H≤q) : Rule30.run (edit x H z p k) t q=Rule30.run x t q :=
  stable _ _ _ _ (Nat.zero_le k) _ _ (by unfold line;omega)

theorem suffix (x : Row) (o d : Int) (s : Nat) (z p : Tape) (k t : Nat) (a : Int)
    (l : d-2*(↑s-↑t)≤a) :
    rail (edit x (intercept o d s) z p k) o t a=rail x o t a := by
  apply untouched
  unfold intercept
  omega

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain
