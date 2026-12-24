import Rule30.BobbinRelayRailTwinStageTurnGatedParityBankPath

/-!
All pulse-count residues are observable at fixed offsets from the first packet, including after all possible switch and repair delays.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

/-- All offsets are relative to the observed packet. The only retained
digit is its parity. The other bits are simultaneous physical taps. -/
def pins (x : Row) (t : Nat) (p : Bool) (d : Nat) : Tape :=
  fun m => if m=0 then p else
    Rule30.run x (t+d) (cursor x t+↑(Head.front p)+↑d-↑(tap m))

variable {N i j d : Nat}

theorem report (u : i≤N) (v : j≤N) (c : Bool) (e : d≤33) :
    let r := pulses N i j
    let x := initial N i j c
    Head.Front x (-951) (endAt r) (odd r) c ∧
    ∀m,pins x (endAt r) (odd r) d m=signal (28+d) m r := by
  obtain ⟨h,z⟩ := unscheduled u v c
  refine ⟨h,?_⟩
  intro m
  by_cases l : m=0
  · subst m;rfl
  rw [pins,if_neg l,z]
  let r := pulses N i j
  rw [show site (endAt r) (Head.front (odd r))+↑(Head.front (odd r))+↑d-↑(tap m)=
       site (start r+(28+d)) (tap m) by unfold site endAt;omega,
      show endAt r+d=start r+(28+d) by unfold endAt;omega]
  exact observed u v c (by omega) (by omega)

theorem readout (u : i≤N) (v : j≤N) (c : Bool) (e : d≤33) (n : Nat) :
    let r := pulses N i j
    let x := initial N i j c
    decode (28+d) (pins x (endAt r) (odd r) d) n = r%2^n :=
  decoded (fun m _ => (report u v c e).2 m)

theorem changed (u : i≤N) (v : j≤N) (c : Bool) (e : d≤33) (n : Nat) (l : Rear.cost j≤i) :
    let k := i-Rear.cost j
    let x := initial N i j c
    let r := bias N+62+k
    decode (28+d) (pins x (endAt r) (odd k) d) n = r%2^n := by
  have h := readout u v c e n
  have a : pulses N i j=bias N+62+(i-Rear.cost j) := by
    unfold pulses
    cases j <;> simp [credit,Rear.cost] at l ⊢ <;> omega
  dsimp only at h
  rw [a,show odd (bias N+62+(i-Rear.cost j))=odd (i-Rear.cost j) by
    unfold odd bias
    apply decide_eq_decide.mpr
    omega] at h
  exact h

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank
