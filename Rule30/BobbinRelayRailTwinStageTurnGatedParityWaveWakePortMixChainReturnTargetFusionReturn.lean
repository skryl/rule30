import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnTargetFusionCanal
import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnTargetFusionExtent

/-!
At two launch dates separated by 120 ticks the precharged input agrees through either fourth register. The later row is compared to itself after the guard phase has settled.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target.Binary.Countdown.Fusion
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Long
variable {x y : Row} {o d : Int} {t m w i k s : Nat} {u v : Bool}

theorem recur (g : Spread.VerifiedWord w) (q : Prefix x o d t size w)
    (p : Delivers x o d t clock 40) : Prefix x o d (t+40) size w := by
  have a := (Spread.agrees q (by decide)).after 40
  intro i l
  rw [←zones]
  exact (a _ (by omega)).trans (Spread.returns g p l)

def warm := 5*(3+4*6153+8*size)

theorem repeated (g : Spread.VerifiedWord w) (q : Fits x o d t 27 (record u v))
    (p : Delivers x o d t clock (m+120)) (l : warm≤m) :
    Equal x x o d (t+m) (t+(m+120)) := by
  unfold warm at l
  obtain ⟨j,h,a⟩ := Spread.ready g q (fun j e => p j (by omega))
  have b : Delivers x o d (t+5*j) clock (m+120-5*j) := by
    intro r f
    rw [Nat.add_assoc,p _ (by omega),clock,clock,show (5*j+r)%5=r%5 by omega]
  have c := recur g a (fun i h => b i (by omega))
  have d' := recur g c (offset b 2 40 (by omega))
  have e := recur g d' (by
    rw [show t+5*j+40+40=t+5*j+20*4 by omega]
    exact offset b 4 40 (by omega))
  rw [show t+5*j+40+40+40=t+5*j+20*6 by omega] at e
  have z := feedEqual (matchPrefix a e) (m:=m-5*j) (f:=clock)
    (fun i h => b i (by omega)) (offset b 6 _ (by omega))
  rw [show t+5*j+(m-5*j)=t+m by omega,
      show t+5*j+20*6+(m-5*j)=t+(m+120) by omega] at z
  exact z

def bound := 6153+2*size

theorem pre (g : Spread.VerifiedWord w) (q : block x o d t=home u)
    {f : Op} {b : Bool} (a : Delivers x o d t (feedAt f b) (onset (m+6))) (l : bound≤m) :
    Equal x x o d (t+onset m) (t+onset (m+6)) := by
  have e := initialPair (f:=f) (b:=b) q (fun i h => a i (by unfold onset;omega))
  have h : Delivers x o d (t+95) clock (20*(m+5)+120) := by
    intro j r
    rw [Nat.add_assoc,a _ (by unfold onset;omega),feedAt,if_neg (by omega),if_neg (by omega),
      if_neg (by omega),clock,clock,show (95+j-55)%5=j%5 by omega]
  have z := repeated g e h (by unfold warm;unfold bound at l;omega)
  rw [show t+95+20*(m+5)=t+onset m by unfold onset;omega,
      show t+95+(20*(m+5)+120)=t+onset (m+6) by unfold onset;omega] at z
  exact z

theorem matched (g : Spread.VerifiedWord w) (q : block x o d t=home u)
    (f : Op) (b : Bool) (k : Nat) (l : bound≤m) :
    Carrier.Agree 5733981
      (frame (precharge x o d t f b k m) o d (epoch t m))
      (frame (precharge x o d t f b k (m+6)) o d (epoch t (m+6))) := by
  obtain ⟨a,p,r,z⟩ := ignite x o d t f b k m
  obtain ⟨A,P,R,Z⟩ := ignite x o d t f b k (m+6)
  have e := pre g ((A.face (by omega)).trans q) P l
  have y : Equal (precharge x o d t f b k m) (precharge x o d t f b k (m+6)) o d t t := by
    intro j h _
    exact (a.lane (by unfold intercept;omega)).trans (A.lane (by unfold intercept;omega)).symm
  have h := feedEqual y p (fun i j => P i (by unfold onset at *;omega))
  exact frameEqual (feedEqual (fun i l r => (h i l r).trans (e i l r)) r R) z Z

end Long

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target.Binary.Countdown.Fusion
