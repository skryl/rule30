import Rule30.BobbinRelayRailTwinStageTurnGatedParityBankSize

/-!
One reader, one activation and n simultaneous physical bits recover the changed unbounded count. Every sampled date through 33 further ticks works.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

variable {i j n d : Nat}

theorem legal (l : i<2^n) : i≤extent n :=
  Nat.le_trans (Nat.le_of_lt l) (dimensions n).1

theorem decodedAll (u : i<2^n) (v : j<2^n) (c : Bool) (l : Rear.cost j≤i) :
    let N := extent n
    let k := i-Rear.cost j
    let r := bias N+62+k
    let x := initial N i j c
    Head.Front x (-951) (endAt r) (odd k) c ∧
    ∀d≤33,decode (28+d) (pins x (endAt r) (odd k) d) n=k := by
  let N := extent n
  let k := i-Rear.cost j
  have a : pulses N i j=bias N+62+k := by
    unfold pulses k
    cases j <;> simp [credit,Rear.cost] at l ⊢ <;> omega
  constructor
  · have f := (unscheduled (legal u) (legal v) c).1
    rw [show pulses (extent n) i j=bias N+62+k from a,
      show odd (bias N+62+k)=odd k by unfold odd bias;apply decide_eq_decide.mpr;omega] at f
    exact f
  intro d e
  have h := changed (legal u) (legal v) c e n l
  dsimp only at h
  rw [Nat.add_mod (bias (extent n)+62),Nat.mod_eq_zero_of_dvd (aligned n),Nat.zero_add,
    Nat.mod_mod,Nat.mod_eq_of_lt (by exact Nat.lt_of_le_of_lt (Nat.sub_le i _) u)] at h
  exact h

theorem single (u : i<2^n) (v : j<2^n) (c : Bool) (l : Rear.cost j≤i) :
    let N := extent n
    let k := i-Rear.cost j
    let x := initial N i j c
    ∃t,Head.Front x (-951) t (odd k) c ∧
      ∀d≤33,decode (28+d) (pins x t (odd k) d) n=k :=
  ⟨_,decodedAll u v c l⟩

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank
