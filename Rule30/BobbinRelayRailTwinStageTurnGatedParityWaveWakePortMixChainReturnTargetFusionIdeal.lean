import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnTargetFusionCharge

/-!
A reference extension sharing precisely the actual two incoming columns.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target.Binary.Countdown.Fusion
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

set_option exponentiation.threshold 7000

def zone (x : Row) (o d : Int) (t : Nat) : Row :=
  Transit.West.shift (Carrier.ray x t) (o+d)

def model (y : Row) (w : Nat) : Row :=
  fun j => if j<0 then y j else w.testBit j.toNat

variable {x y : Row} {o d : Int} {t m w i k : Nat} {u v : Bool}

theorem zones (x : Row) (o d : Int) (t i : Nat) (j : Int) :
    Carrier.ray (zone x o d t) i j=rail x o (t+i) (d+j) := by
  rw [zone,Transit.West.shift_ray,←Carrier.add,Transit.West.shift,Carrier.ray,rail,
    show j+(o+d)-↑(t+i:Nat)=o-↑(t+i:Nat)+(d+j) by omega]

theorem basic (y : Row) (w : Nat) : Fits (model y w) 0 0 0 width (certain w) := by
  intro i l
  simp only [certain,rail,Rule30.run,model,Int.ofNat_zero,Int.sub_zero,Int.zero_add,
    if_neg (show ¬(↑i:Int)<0 by omega),show (↑i:Int).toNat=i by omega,
    Nat.testBit_xor,Nat.testBit_two_pow_sub_one,decide_eq_true l]
  cases w.testBit i <;> decide

theorem flows (h : Delivers x o d t clock m) (w : Nat) :
    Delivers (model (zone x o d t) w) 0 0 0 clock m := by
  have p : Carrier.Agree (-1) (model (zone x o d t) w) (zone x o d t) :=
    fun i l => if_pos (by omega)
  intro j l
  have e (i : Int) (b : i≤-1) :
      rail (model (zone x o d t) w) 0 (0+j) i=rail x o (t+j) (d+i) := by
    rw [Nat.zero_add,←zones,←p.after j i b,rail,Carrier.ray,
      show (0:Int)-↑j+i=i-↑j by omega]
  rw [←h j l,wire,wire,e _ (by decide),e _ (by decide)]
  rfl

theorem running (p : Delivers x o d t clock m) (w : Nat)
    (l : k≤m) (q : i<width) :
    accepts (Carrier.ray (model (zone x o d t) w) k i)
      ((Decoder.scan (certain w) k).ones.testBit i)
      ((Decoder.scan (certain w) k).zeros.testBit i) := by
  have r := Decoder.carried (r:=k) (basic (zone x o d t) w) (fun j h => flows p w j (by omega))
  have g := r i q
  rw [rail,Nat.zero_add,show (0:Int)-↑k+(0+↑i)=↑i-↑k by omega] at g
  exact g

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target.Binary.Countdown.Fusion
