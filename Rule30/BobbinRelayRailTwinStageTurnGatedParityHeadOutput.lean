import Rule30.BobbinRelayRailTwinStageTurnGatedParityHeadStart

/-!
A single unscheduled test of the edge detects the computed adder and its automatic return.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Head
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

def adder (p : Bool) := span p-4

def Result (x : Row) (a : Int) (t : Nat) (p c : Bool) :=
  let y := Rule30.run x t
  let z := follow x a t
  let u := z+↑(adder p)
  Front x a t p c ∧ Packet y z p c ∧
  y u=(p || c) ∧ y (u+1)=carry p c ∧ y (u+2)=(p ^^ c) ∧ y (u+3)=(p ^^ c) ∧
  Fire x t z (waitTicks p c)

variable {x : Row} {t k N i j : Nat} {a z : Int} {p b c : Bool} {f : Program}

theorem resultOf (l : Edge x a) (h : First x t z p c) :
    Result x a t p c := by
  obtain ⟨e,r⟩ := observes l h
  dsimp only [Result]
  rw [r]
  refine ⟨e,h.1,?_,?_,?_,?_,firing h.1⟩
  · rw [h.1.2 (adder p) (by cases p <;> decide)]
    cases p <;> cases c <;> decide
  · rw [show z+↑(adder p)+1=z+↑(adder p+1 : Nat) by omega,
      h.1.2 (adder p+1) (by cases p <;> decide)]
    cases p <;> cases c <;> decide
  · rw [show z+↑(adder p)+2=z+↑(adder p+2 : Nat) by omega,
      h.1.2 (adder p+2) (by cases p <;> decide)]
    cases p <;> cases c <;> decide
  rw [show z+↑(adder p)+3=z+↑(adder p+3 : Nat) by omega,
    h.1.2 (adder p+3) (by cases p <;> decide)]
  cases p <;> cases c <;> decide

theorem singleRun (l : Legal ⟨0,b⟩ f k) :
    let r := count b f k
    Result (Parity.initial b f k) (-↑(cut k)-43) (time r+28) (odd r) (result b f k).b := by
  have d : drop (Parity.source b f k) (cut k)=raw := by rw [Parity.source,Rec.tail]
  exact resultOf (beginOne (by unfold cut;omega) d) (program l)

theorem registers (u : i≤N) (v : j≤N) (c : Bool) :
    let r := pulses N i j
    Result (Recovery.initial N i j c) (-951) (28+15*r+28) (odd r) c :=
  resultOf (beginTwo (Recovery.ready u v c)) (two u v c)

theorem unbounded (i j : Nat) (c : Bool) :
    let r := pulses (i+j) i j
    Result (Recovery.initial (i+j) i j c) (-951) (28+15*r+28) (odd r) c :=
  registers (by omega) (by omega) c

theorem updated (u : i≤N) (v : j≤N) (c : Bool) (l : Rear.cost j≤i) :
    let k := i-Rear.cost j
    Result (Recovery.initial N i j c) (-951) (28+15*(bias N+62+k)+28) (odd k) c := by
  have g := registers u v c
  dsimp only at g
  have h : pulses N i j=bias N+62+(i-Rear.cost j) := by
    unfold pulses
    cases j <;> simp [credit,Rear.cost] at l ⊢ <;> omega
  rw [h,show odd (bias N+62+(i-Rear.cost j))=odd (i-Rear.cost j) by
    unfold odd bias
    apply decide_eq_decide.mpr
    omega] at g
  exact g

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Head
