import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnTargetClockZero
import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnTargetClockProgram

/-!
Clock-aligned physical zero tests and consequent writes on the generated and autonomous launches.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target.Binary.Countdown
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

variable {x : Row} {o d : Int} {t k : Nat} {b w : Bool} {f : Op}

theorem recurring (q : Fits x o d t 27 (record b w))
    (a : Delivers x o d t clock (5*k+20)) :
    ∃u v,number u v=(number b w+3*k)%4 ∧ ZeroPort x o d (t+20+5*k) u v := by
  obtain ⟨u,v,e,p⟩ := countdown (n:=k) q (fun i l => a i (by omega))
  have h : Delivers x o d (t+5*k) clock 20 := by
    intro i l
    rw [Nat.add_assoc,a _ (by omega),clock,clock,show (5*k+i)%5=i%5 by omega]
  rw [show t+20+5*k=t+5*k+20 by omega]
  exact ⟨u,v,e,port p h⟩

theorem autonomousPort (f : Op) (w b : Bool) (y : Tape) (n k : Nat) :
    ∃u v,number u v=(number b (f b w)+3*k)%4 ∧
      ZeroPort (launch f w b y n) 0 0 (120+5*k) u v := by
  obtain ⟨_,_,g,z⟩ := launchExteriors f w b y n
  exact recurring (atHundred z g) (every z (5*k+20))

theorem afterLoad {j : Nat} (q : cells x o d (t+10)=loaded b w)
    (a : Delivers x o d t (feedAt f w) (span k))
    (l : j+4≤4*k+1) :
    ∃u v,number u v=(number b (f b w)+3*j)%4 ∧ ZeroPort x o d (t+115+5*j) u v := by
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
  have y : Delivers x o d (t+10+85) clock (5*j+20) := by
    intro i h
    rw [show t+10+85+i=t+(95+i) by omega,a _ (by unfold span;omega),feedAt,
      if_neg (by omega),if_neg (by omega),if_neg (by omega),clock,clock,
      show (95+i-55)%5=i%5 by omega]
  exact recurring (activate q s g p) y

theorem generatedPort {T n N r u U : Nat} {c : Bool} {a a' : Tape}
    (p : Program (program x o T n N r u U c a a' f w k) x o T n N r u U a a' f w k)
    (j v : Bool) (i : Nat) (l : i+4≤4*k+1) :
    let t := endAt (date N r+u) 0 U
    let Y := program x o T n N r u U c a a' f w k j v
    ∃s z,number s z=(number (j && v) (f (j && v) w)+3*i)%4 ∧
      ZeroPort Y (origin N) (address x o T n) (t+115+5*i) s z := by
  intro t Y
  have e := (p.2.1 j v).1.1
  exact afterLoad e (preserves _ x _ o _ t U f w k).2 l

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target.Binary.Countdown
