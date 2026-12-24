import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixCharge

/-!
Linear responses at the seventh offset force an impossible eight-tick period on pairs.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

theorem disallow {a : Tape} {p : Nat} (h : Nor.Anti a 0 (8*p))
    (q : Nat) (w : ∀k,a (q+8*k)=a (q+8*k+8)) : False := by
  have u (k : Nat) : a (q+8*k)=a q := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [show q+8*(k+1)=q+8*k+8 by omega,←w k,ih]
  have y := u p
  rw [h _ (by omega)] at y
  cases e : a q <;> simp [e] at y

theorem rectangle (a b c d e : Bool) :
    (a ^^ b)=(c ^^ d) → (b ^^ c)=(d ^^ e) → a=e := by
  revert a b c d e
  decide +kernel

theorem separate (a b : Bool) :
    (((!b) && a) ^^ ((!(!b)) && (!a)))=(a ^^ b) := by
  cases a <;> cases b <;> rfl

variable {X : Four} {p s t : Nat}

theorem profileLow (h : Sources X (8*p)) (w : Uniform X t false)
    (u : Bool) (k : Nat) :
    let q := t+8*p+2
    let i := q+2*k+5
    let a := (X false false).a
    let v := if u then 4 else 0
    (low (X u false) i ^^ low (X u true) i)=(a (q+2*k+v) ^^ a (q+2*k+2+v)) := by
  dsimp only
  rw [lowResult (h.1 u false) (h.2.1 u false) (w u false),
    lowResult (h.1 u true) (h.2.1 u true) (w u true)]
  simp only [h.2.2 u false,h.2.2 u true,Bool.xor_false,Bool.xor_true]
  exact separate _ _

theorem narrow (h : Sources X (8*p)) (w : Uniform X t false)
    (l : s≤t) (e : Linear X low s) : False := by
  let q := t+8*p+2
  let a := (X false false).a
  have y (k : Nat) :
      (a (q+2*k) ^^ a (q+2*k+2))=(a (q+2*k+4) ^^ a (q+2*k+2+4)) := by
    have r := e (q+2*k+5) (by unfold q;omega)
    exact (profileLow h w false k).symm.trans (r.trans (profileLow h w true k))
  apply disallow (h.2.1 false false) q
  intro i
  have v := y (4*i)
  have z := y (4*i+1)
  rw [show q+2*(4*i)=q+8*i by omega] at v
  rw [show q+2*(4*i+1)=q+8*i+2 by omega] at z
  exact rectangle _ _ _ _ _ v z

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix
