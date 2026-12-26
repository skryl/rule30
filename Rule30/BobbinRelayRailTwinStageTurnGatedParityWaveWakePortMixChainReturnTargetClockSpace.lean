import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnTargetClockOutputs

/-!
A width-independent continuation certificate for arithmetic output lanes.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target.Binary.Countdown
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Decoder

def grow (a : Mask) (q : Pair) : Mask :=
  let b := cons q.2 a
  let c := cons q.1 b
  let yes := a.ones ||| b.ones
  let no := a.zeros &&& b.zeros
  ⟨((c.ones &&& no) ||| (c.zeros &&& yes)),
    ((c.zeros &&& no) ||| (c.ones &&& yes))⟩

variable {x : Row} {o d : Int} {t r w : Nat} {a : Mask} {b : Bool}

private theorem sound : ∀a b c u v p q r s : Bool,
    accepts a u v → accepts b p q → accepts c r s →
    accepts (c ^^ (b || a)) ((r && (v && q)) || (s && (u || p)))
      ((s && (v && q)) || (r && (u || p))) := by
  decide +kernel

theorem advance (h : Fits x o d t w a) :
    Fits x o d (t+1) w (grow a (wire x o d t)) := by
  let q := wire x o d t
  have u := raised h (b:=q.2) rfl
  have v := raised u (b:=q.1) (by rw [show d-1-1=d-2 by omega];rfl)
  intro i l
  have g := sound _ _ _ _ _ _ _ _ _ (h i l) (u i (by omega)) (v i (by omega))
  have e := tick x o t (d-1-1+↑i)
  rw [show d-1-1+↑i+2=d+↑i by omega,show d-1-1+↑i+1=d-1+↑i by omega] at e
  rw [e]
  simp only [grow,
    Nat.testBit_or,Nat.testBit_and]
  exact g

def scan (a : Mask) : Nat → Mask
  | 0 => a
  | i+1 => grow (scan a i) (clock i)

theorem carried (h : Fits x o d t w a) (p : Delivers x o d t clock r) :
    Fits x o d (t+r) w (scan a r) := by
  induction r with
  | zero => exact h
  | succ n ih =>
    have z := advance (ih (fun i l => p i (by omega)))
    rw [p n (by omega)] at z
    exact z

theorem extend {u v : Bool} (h : Fits x o d t 27 (record u v)) :
    Fits x o d t 75 (record u v) := by
  have g : ∀b e,∀j : Fin 48,(record b e).ones.testBit (27+j.val)=false ∧
      (record b e).zeros.testBit (27+j.val)=false := by decide +kernel
  intro i l
  by_cases q : i<27
  · exact h i q
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show 27≤i by omega)
  have r := g u v ⟨k,by omega⟩
  dsimp only at r
  simp only [accepts,r.1,r.2,Bool.false_eq_true,false_implies,and_self]

end Decoder

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target.Binary.Countdown
