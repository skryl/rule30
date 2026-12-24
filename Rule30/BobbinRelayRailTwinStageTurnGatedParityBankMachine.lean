import Rule30.BobbinRelayRailTwinStageTurnGatedParityBankCompact

/-!
The complete two-register bank result on one ordinary Rule 30 orbit.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

/-- One launch, with a physical second test following the repair, and a
simultaneous representation of the entire updated count still present. -/
theorem machine {i j n : Nat} (l : 3≤n) (u : i<2^n) (v : j<2^n) (c : Bool)
    (g : Rear.cost j≤i) :
    let N := extent n
    let x := initial N i j c
    let k := i-Rear.cost j
    ∃t,Head.Front x (-951) t (odd k) c ∧
      Return x t (cursor x t) (Head.waitTicks (odd k) c) ∧
      (∀d≤33,decode (28+d) (pins x t (odd k) d) n=k) ∧
      visible (odd k) (odd (k/2)) (odd (k/4)) (fun d => layer x (t+d)) ∧
      layer x (t+18) 124=(layer x (t+17) 124 ^^ decide (k%4≠1)) := by
  let N := extent n
  let k := i-Rear.cost j
  let r := pulses N i j
  have d : pulses (extent n) i j=bias (extent n)+62+k := by
    unfold pulses k
    cases j <;> simp [credit,Rear.cost] at g ⊢ <;> omega
  have e : odd (pulses (extent n) i j)=odd k := by
    rw [d]
    unfold odd bias
    apply decide_eq_decide.mpr
    omega
  have h := decodedAll u v c g
  have f := repaired (legal u) (legal v) c
  dsimp only at h f
  rw [e] at f
  refine ⟨endAt r,?_,f,?_,physical u v l c g⟩
  · unfold r N
    rw [d]
    exact h.1
  unfold r N
  rw [d]
  exact h.2

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank
