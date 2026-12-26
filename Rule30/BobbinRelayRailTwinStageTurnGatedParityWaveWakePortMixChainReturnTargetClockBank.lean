import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnTargetClockDecoder

/-!
Simultaneous sixteen-way output from a generated countdown, throughout a selectable duration.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target.Binary.Countdown
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

variable {x : Row} {o d : Int} {t k : Nat} {b w : Bool} {f : Op}

namespace Decoder

theorem fromCells {j : Nat} (q : cells x o d (t+10)=loaded b w)
    (a : Delivers x o d t (feedAt f w) (span k))
    (l : j+20≤4*k+1) :
    ∃u v,number u v=(number b (f b w)+3*j)%4 ∧ Outputs x o d (t+195+5*j) u v := by
  have s : Delivers x o d (t+10) silence 32 := by
    intro i p
    rw [Nat.add_assoc,a _ (by unfold span;omega),feedAt,if_neg (by omega),if_pos (by omega),
      show 10+i-10=i by omega]
  have g : Delivers x o d (t+10+32) (selectGate f) 13 := by
    intro i p
    rw [show t+10+32+i=t+(42+i) by omega,a _ (by unfold span;omega),feedAt,
      if_neg (by omega),if_neg (by omega),if_pos (by omega),show 42+i-42=i by omega]
  have p : Delivers x o d (t+10+45) clock 40 := by
    intro i h
    rw [show t+10+45+i=t+(55+i) by omega,a _ (by unfold span;omega),feedAt,
      if_neg (by omega),if_neg (by omega),if_neg (by omega),show 55+i-55=i by omega]
  have y : Delivers x o d (t+10+85) clock (5*j+100) := by
    intro i h
    rw [show t+10+85+i=t+(95+i) by omega,a _ (by unfold span;omega),feedAt,
      if_neg (by omega),if_neg (by omega),if_neg (by omega),clock,clock,
      show (95+i-55)%5=i%5 by omega]
  exact repeatedly (activate q s g p) y

theorem generatedOutputs {T n N r u U : Nat} {c : Bool} {a a' : Tape}
    (p : Program (program x o T n N r u U c a a' f w k) x o T n N r u U a a' f w k)
    (j v : Bool) (i : Nat) (l : i+20≤4*k+1) :
    let t := endAt (date N r+u) 0 U
    let Y := program x o T n N r u U c a a' f w k j v
    ∃s z,number s z=(number (j && v) (f (j && v) w)+3*i)%4 ∧
      Outputs Y (origin N) (address x o T n) (t+195+5*i) s z := by
  intro t Y
  have e := (p.2.1 j v).1.1
  exact fromCells e (preserves _ x _ o _ t U f w k).2 l

end Decoder

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target.Binary.Countdown
