import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnTargetClockAuto

/-!
Six more physical lanes expose a zero flag and the next write that it controls.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target.Binary.Countdown
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

def wide (a : Mask) (q : Pair) : Mask :=
  let b := cons q.2 a
  let c := cons q.1 b
  let yes := a.ones ||| b.ones
  let no := a.zeros &&& b.zeros
  ⟨((c.ones &&& no) ||| (c.zeros &&& yes)) % 2^33,
    ((c.zeros &&& no) ||| (c.ones &&& yes)) % 2^33⟩

variable {x : Row} {o d : Int} {t r : Nat} {a : Mask} {b : Bool}

private theorem soundWide : ∀a b c u v p q r s : Bool,
    accepts a u v → accepts b p q → accepts c r s →
    accepts (c ^^ (b || a)) ((r && (v && q)) || (s && (u || p)))
      ((s && (v && q)) || (r && (u || p))) := by
  decide +kernel

theorem advanceWide (h : Fits x o d t 33 a) :
    Fits x o d (t+1) 33 (wide a (wire x o d t)) := by
  let q := wire x o d t
  have u := raised h (b:=q.2) rfl
  have v := raised u (b:=q.1) (by rw [show d-1-1=d-2 by omega];rfl)
  intro i l
  have g := soundWide _ _ _ _ _ _ _ _ _ (h i l) (u i (by omega)) (v i (by omega))
  have e := tick x o t (d-1-1+↑i)
  rw [show d-1-1+↑i+2=d+↑i by omega,show d-1-1+↑i+1=d-1+↑i by omega] at e
  rw [e]
  simp only [wide,Nat.testBit_mod_two_pow,decide_eq_true l,Bool.true_and,
    Nat.testBit_or,Nat.testBit_and]
  exact g

def driftWide (a : Mask) : Nat → Mask
  | 0 => a
  | i+1 => wide (driftWide a i) (clock i)

theorem carried (h : Fits x o d t 33 a) (p : Delivers x o d t clock r) :
    Fits x o d (t+r) 33 (driftWide a r) := by
  induction r with
  | zero => exact h
  | succ n ih =>
    have z := advanceWide (ih (fun i l => p i (by omega)))
    rw [p n (by omega)] at z
    exact z

theorem enlarge {u v : Bool} (h : Fits x o d t 27 (record u v)) :
    Fits x o d t 33 (record u v) := by
  have g : ∀b e,∀j : Fin 6,(record b e).ones.testBit (27+j.val)=false ∧
      (record b e).zeros.testBit (27+j.val)=false := by decide +kernel
  intro i l
  by_cases q : i<27
  · exact h i q
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show 27≤i by omega)
  have r := g u v ⟨k,by omega⟩
  dsimp only at r
  simp only [accepts,r.1,r.2,Bool.false_eq_true,false_implies,and_self]

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target.Binary.Countdown
