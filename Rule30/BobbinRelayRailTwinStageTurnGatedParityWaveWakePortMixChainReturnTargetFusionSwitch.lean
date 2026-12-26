import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnTargetFusionCouple

/-!
One additional input toggles the third digit without changing either generated control, the fixed backgrounds or the sampling date.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target.Binary.Countdown.Fusion
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

def limit (t m : Nat) := t+onset (m+3)+44

def tune (x : Row) (o d : Int) (t : Nat) (f : Op) (w : Bool) (k m : Nat) (i : Bool) :=
  place (precharge x o d t f w k (if i then m else m+3)) o d (limit t m)

def Dual (Y : Bool → Row) (o d : Int) (t : Nat) (u v c b : Bool) (k m : Nat) :=
  (∀i,Exterior (Y i) (limit t m) ∧ Installed (Y i) o d t u v c b k (if i then m else m+3)) ∧
  Choice (Y true) (Y false) o d (epoch t (m+3)) c b

variable {x : Row} {o d : Int} {t k m : Nat} {u v c b : Bool} {f g h : Op}

theorem switch (p : block x o d t=home u) (q : Fixed x t) (f : Op) (w : Bool)
    (a : Routes k 44 g h) (l : 6153≤m) :
    Dual (tune x o d t f w k m) (o-biasAt o d (limit t m)) d t
      u (f u w) (g u (f u w)) (h u (f u w)) k m := by
  have s := primed (g:=g) (h:=h) (k:=k) p f w a l
  have r := primed (g:=g) (h:=h) (k:=k) (m:=m+3) p f w a (by omega)
  have A := placeInstalled s (limit t m)
  have B := placeInstalled r (limit t m)
  simp only [Dual,tune,Bool.false_eq_true,if_false,if_true]
  refine ⟨?_,couple A B⟩
  intro i
  cases i <;> simp only [Bool.false_eq_true,if_true,if_false]
  · exact ⟨exterior r.2.2.2.2.1 (east q (ignite x o d t f w k (m+3)).1),B⟩
  exact ⟨exterior (past s) (east q (ignite x o d t f w k m).1),A⟩

theorem sameData (x : Row) (o d : Int) (t : Nat) (f : Op) (w : Bool) (k m : Nat)
    (j : Int) (l : intercept (o-biasAt o d (limit t m)) d t≤j) :
    tune x o d t f w k m true j=tune x o d t f w k m false j := by
  simp only [tune,Bool.false_eq_true,if_false,if_true,place,Transit.West.shift]
  let r := j+biasAt o d (limit t m)
  have b : intercept o d t≤r := by unfold r;unfold intercept at *;omega
  exact ((ignite x o d t f w k m).1 r b).trans ((ignite x o d t f w k (m+3)).1 r b).symm

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target.Binary.Countdown.Fusion
