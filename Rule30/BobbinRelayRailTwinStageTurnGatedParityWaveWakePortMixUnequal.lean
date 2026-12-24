import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixHigh

/-!
At least one of three literal outputs must mix the two choices at arbitrarily late dates.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

variable {X : Four} {p s t : Nat}

theorem doubles (a b : Bool) :
    ((!(a && b)) ^^ (!((!a) && (!b))))=(!(a ^^ b)) := by
  cases a <;> cases b <;> rfl

theorem profileHigh (h : Sources X (8*p)) (w : Uniform X t true)
    (u : Bool) (k : Nat) (l : 4+2*p≤k) :
    let j := pos t (k+2)+2
    let a := (X false false).a
    let v := if u then 4 else 0
    (high (X u false) j ^^ high (X u true) j)=
      (!(a (pos t k+v) ^^ a (pos t (k+1)+v))) := by
  dsimp only
  rw [highResult (h.1 u false) (h.2.1 u false) (w u false) _ l,
    highResult (h.1 u true) (h.2.1 u true) (w u true) _ l]
  simp only [h.2.2 u false,h.2.2 u true,Bool.xor_false,Bool.xor_true]
  exact doubles _ _

theorem wide (h : Sources X (8*p)) (w : Uniform X t true)
    (l : s≤t) (e : Linear X high s) : False := by
  let m := 4+2*p
  apply disallow (h.2.1 false false) (pos t m)
  intro i
  let k := m+2*i
  have u : 4+2*p≤k := by unfold k m;omega
  have r := e (pos t (k+2)+2) (by unfold pos;omega)
  have g := (profileHigh h w false k u).symm.trans (r.trans (profileHigh h w true k u))
  simp only [Bool.false_eq_true,↓reduceIte,Nat.add_zero,
    show pos t k+4=pos t (k+1) by unfold pos;omega,
    show pos t (k+1)+4=pos t (k+2) by unfold pos;omega] at g
  rw [show pos t m+8*i=pos t k by unfold pos k;omega,
    show pos t k+8=pos t (k+2) by unfold pos;omega]
  cases a : (X false false).a (pos t k) <;>
    cases b : (X false false).a (pos t (k+1)) <;>
    cases c : (X false false).a (pos t (k+2)) <;> simp [a,b,c] at g ⊢

theorem nonlinear (h : Sources X (8*p)) (s : Nat) :
    ¬(Linear X Arm.b s ∧ Linear X low s ∧ Linear X high s) := by
  rintro ⟨a,b,c⟩
  obtain ⟨t,u,m,r⟩ := classify h a
  cases m with
  | false => exact narrow h r u b
  | true => exact wide h r u c

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix
