import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturn

/-!
Attach a prescribed terminal half-line without altering any earlier east-cone samples.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

/-- A completely specified initial row. At time T all sites strictly
west of H+T must equal z, while all initial sites from H eastward stay put. -/
def splice (x : Row) (H : Int) : Nat → Row → Row
  | 0,z => fun i => if H≤i then x i else z i
  | t+1,z => splice x H t (pull (Rule30.run x t) (↑t+H) z)

theorem untouched (x : Row) (H : Int) (T : Nat) (z : Row) (i : Int) (l : H≤i) :
    splice x H T z i=x i := by
  induction T generalizing z with
  | zero => exact if_pos l
  | succ T ih => exact ih _

theorem preserved (x : Row) (H : Int) (T : Nat) (z : Row) (t : Nat)
    (i : Int) (l : ↑t+H≤i) :
    Rule30.run (splice x H T z) t i=Rule30.run x t i :=
  eastCone (z:=H-1) (fun _ h => untouched _ _ _ _ _ (by omega)) _ _ (by omega)

theorem terminal (x : Row) (H : Int) (T : Nat) (z : Row)
    (i : Int) (l : i<↑T+H) :
    Rule30.run (splice x H T z) T i=z i := by
  induction T generalizing z i with
  | zero => exact if_neg (by omega)
  | succ T ih =>
    let w := pull (Rule30.run x T) (↑T+H) z
    have a : Rule30.run (splice x H T w) T=w := by
      funext j
      by_cases q : j<↑T+H
      · exact ih _ _ q
      exact (preserved x H T w T j (by omega)).trans (east _ _ _ _ (by omega)).symm
    rw [splice,Rule30.run,a]
    exact previous _ _ _ _ (by omega)

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return
