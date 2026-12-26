import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnTargetFusionLong

/-!
Equal filled prefixes propagate through identical bridge programs even when their start dates differ.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target.Binary.Countdown.Fusion
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Long

def Equal (x y : Row) (o d : Int) (s t : Nat) :=
  ∀j : Int,0≤j → j<↑size → rail x o s (d+j)=rail y o t (d+j)

variable {x y : Row} {o d : Int} {s t m w : Nat} {f : Feed}

theorem matchPrefix (a : Prefix x o d s size w) (b : Prefix y o d t size w) :
    Equal x y o d s t := by
  intro j l h
  rw [show j=↑j.toNat by omega,a _ (by omega),b _ (by omega)]

theorem nextEqual (r : Equal x y o d s t) (p : wire x o d s=wire y o d t) :
    Equal x y o d (s+1) (t+1) := by
  have h (i : Int) (l : -2≤i) (u : i<↑size) : rail x o s (d+i)=rail y o t (d+i) := by
    by_cases k : 0≤i
    · exact r i k u
    rcases (show i= -2 ∨ i= -1 by omega) with e|e
    · rw [show d+i=d-2 by omega]
      exact congrArg Prod.fst p
    rw [show d+i=d-1 by omega]
    exact congrArg Prod.snd p
  intro j l u
  rw [show d+j=d+(j-2)+2 by omega,tick,tick,
    show d+(j-2)+1=d+(j-1) by omega,show d+(j-2)+2=d+j by omega,
    h _ (by omega) (by omega),h _ (by omega) (by omega),h _ (by omega) (by omega)]

theorem feedEqual (r : Equal x y o d s t) (a : Delivers x o d s f m)
    (b : Delivers y o d t f m) : Equal x y o d (s+m) (t+m) := by
  induction m with
  | zero => exact r
  | succ k ih =>
    exact nextEqual (ih (fun i l => a i (by omega)) (fun i l => b i (by omega)))
      ((a k (by omega)).trans (b k (by omega)).symm)

theorem frameEqual (r : Equal x y o d s t) (a : wall x o d s) (b : wall y o d t) :
    Carrier.Agree 5733981 (frame x o d (s+156)) (frame y o d (t+156)) := by
  rw [later,later]
  apply Carrier.Agree.after
  intro j u
  by_cases l : j<0
  · rw [a.west j (by omega),b.west j (by omega)]
  by_cases k : j<6
  · rw [show j=↑j.toNat by omega,a.known _ (by omega),b.known _ (by omega)]
  rw [atFrame,atFrame,show d-6+j=d+(j-6) by omega]
  exact r _ (by omega) (by unfold size;omega)

end Long

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target.Binary.Countdown.Fusion
