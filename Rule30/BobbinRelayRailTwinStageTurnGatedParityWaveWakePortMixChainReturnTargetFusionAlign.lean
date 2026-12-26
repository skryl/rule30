import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnTargetFusionCert

/-!
A short packed return calibrates the actual exposed digit at the common bank date, independently of every later lane.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target.Binary.Countdown.Fusion
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

set_option exponentiation.threshold 8500

def cycles (c : Bool) := if c then 2852 else 852
def span (c : Bool) := EpochFork.far c-5

def Reaches (k : Nat) (u v c b e : Bool) :=
  cycleN (pattern (expanded u v) k 44) (cycles c) % 2^(span c) =
    (EpochFork.Bank.word c b e >>> 6) % 2^(span c)

def template (c b e : Bool) : Row :=
  fun j => if j<0 then EpochFork.stock j else (EpochFork.Bank.word c b e).testBit j.toNat

variable {x : Row} {o d : Int} {t m k a : Nat} {u v c b e : Bool}

theorem reference (c b e : Bool) :
    EpochFork.Holds (template c b e) EpochFork.Bank.width (EpochFork.Bank.word c b e) :=
  ⟨fun i l => if_pos (by omega),fun _ _ => if_neg (by omega)⟩

theorem prefixAgree (p : wall x o d t) (q : Prefix x o d t width a)
    (r : a % 2^(span c) = (EpochFork.Bank.word c b e >>> 6) % 2^(span c)) :
    Carrier.Agree (↑(EpochFork.far c)) (frame x o d t) (template c b e) := by
  have B := reference c b e
  have H := EpochFork.Bank.low B
  intro j l
  by_cases s : j<0
  · rw [p.west j (by omega),B.west j (by omega)]
  by_cases z : j<6
  · have e0 : EpochFork.state c b%2^6=60 := by cases c <;> cases b <;> decide
    rw [show j=↑j.toNat by omega,p.known _ (by omega),H.known _ (by omega),
      ←e0,Nat.testBit_mod_two_pow,decide_eq_true (show j.toNat<6 by omega),Bool.true_and]
  let i := (j-6).toNat
  have y : i<span c := by unfold i span;omega
  have w : span c≤width := by cases c <;> decide
  have f : EpochFork.far c<EpochFork.Bank.width := by cases c <;> decide
  have g := congrArg (fun n : Nat => n.testBit i) r
  simp only [Nat.testBit_mod_two_pow,decide_eq_true y,Bool.true_and,Nat.testBit_shiftRight] at g
  rw [show j=↑(6+i:Nat) by unfold i;omega,B.known _ (by unfold i;omega),atFrame,
    show d-6+↑(6+i:Nat)=d+↑i by omega,q _ (by omega),g]

theorem arrived (p : Installed x o d t u v c b k m) (r : Reaches k u v c b e) :
    Carrier.Agree (↑(EpochFork.far c))
      (frame x o d (t+onset m+44+3*cycles c)) (template c b e) := by
  obtain ⟨_,_,q,f,w,_⟩ := p
  exact prefixAgree (sustained w (cycles c)) (cycleSound (patternSound q f) w (cycles c)) r

theorem dateValue (p : Installed x o d t u v c b k m) (r : Reaches k u v c b e) :
    Carrier.ray (frame x o d (epoch t m)) EpochFork.Bank.delay (↑(EpochFork.far c))=(!e) := by
  let n := if c then 8562 else 8812
  have clockTime : 156+EpochFork.Bank.delay=3*cycles c+(24*n+12) := by
    unfold n
    cases c <;> decide
  have h := (arrived p r).after (24*n+12) (↑(EpochFork.far c)) (by omega)
  have v0 := EpochFork.Bank.flip (EpochFork.Bank.lap (reference c b e) n)
  rw [←Carrier.add] at v0
  rw [←later,epoch,Nat.add_assoc,clockTime,←Nat.add_assoc,later x o d _ (24*n+12),h]
  exact (EpochFork.Bank.carry v0).2.1

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target.Binary.Countdown.Fusion
