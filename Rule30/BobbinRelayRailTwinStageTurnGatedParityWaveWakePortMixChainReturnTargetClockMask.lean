import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnTargetBinaryAssembly

/-!
A ternary simulation certificate on 27 skew lanes. An unset bit in both masks leaves the cell unconstrained.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target.Binary.Countdown
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

structure Mask where
  ones : Nat
  zeros : Nat
  deriving DecidableEq

abbrev accepts (b p n : Bool) := (p=true → b=true) ∧ (n=true → b=false)

def Fits (x : Row) (o d : Int) (t r : Nat) (a : Mask) :=
  ∀i<r,accepts (rail x o t (d+↑i)) (a.ones.testBit i) (a.zeros.testBit i)

def cons (b : Bool) (a : Mask) : Mask :=
  ⟨(a.ones <<< 1) ||| b.toNat,(a.zeros <<< 1) ||| (!b).toNat⟩

def feed (a : Mask) (q : Pair) : Mask :=
  let b := cons q.2 a
  let c := cons q.1 b
  let yes := a.ones ||| b.ones
  let no := a.zeros &&& b.zeros
  ⟨((c.ones &&& no) ||| (c.zeros &&& yes)) % 2^27,
    ((c.zeros &&& no) ||| (c.ones &&& yes)) % 2^27⟩

variable {x : Row} {o d : Int} {t r : Nat} {a : Mask} {b : Bool}

theorem raised (h : Fits x o d t r a) (l : rail x o t (d-1)=b) :
    Fits x o (d-1) t (r+1) (cons b a) := by
  intro i p
  cases i with
  | zero =>
    rw [show d-1+↑(0:Nat)=d-1 by omega,l]
    cases b <;> simp [cons,accepts,Nat.testBit_or,Nat.testBit_shiftLeft]
  | succ i =>
    have v (u : Bool) : u.toNat.testBit (i+1)=false := by
      cases u <;> simp [Bool.toNat,Nat.testBit_succ]
    rw [show d-1+↑(i+1:Nat)=d+↑i by omega]
    simp only [cons,Nat.testBit_or,Nat.testBit_shiftLeft,v,Bool.or_false,
      Nat.add_sub_cancel,decide_eq_true (show i+1≥1 by omega),Bool.true_and]
    exact h _ (by omega)

private theorem sound : ∀a b c u v p q r s : Bool,
    accepts a u v → accepts b p q → accepts c r s →
    accepts (c ^^ (b || a)) ((r && (v && q)) || (s && (u || p)))
      ((s && (v && q)) || (r && (u || p))) := by
  decide +kernel

theorem advance (h : Fits x o d t 27 a) :
    Fits x o d (t+1) 27 (feed a (wire x o d t)) := by
  let q := wire x o d t
  have u := raised h (b:=q.2) rfl
  have v := raised u (b:=q.1) (by rw [show d-1-1=d-2 by omega];rfl)
  intro i l
  have g := sound _ _ _ _ _ _ _ _ _ (h i l) (u i (by omega)) (v i (by omega))
  have e := tick x o t (d-1-1+↑i)
  rw [show d-1-1+↑i+2=d+↑i by omega,show d-1-1+↑i+1=d-1+↑i by omega] at e
  rw [e]
  simp only [feed,Nat.testBit_mod_two_pow,decide_eq_true l,Bool.true_and,
    Nat.testBit_or,Nat.testBit_and]
  exact g

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target.Binary.Countdown
