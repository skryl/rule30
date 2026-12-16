import Rule30.QueueVetoRelayTable

/-! Exactly 115 initial eastern cells force this relay's late packet
at tick 165. With only 114 fixed, a zero-tailed completion gives
a different packet at exactly the putative read. -/
namespace Rule30.QueueVeto.Relay
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Packet Plan.Packed
open MovingLink MovingLink.Relay

variable {x : Row} {b : Int} {w n t : Nat}

theorem cross (h : Loaded x b 115 (word false true)) :
    trace x b 3 53 ∧ Loaded (run x 53) (b+41) 56 (payload true) := by
  have e : transit.holds x b := extend h.2 (by decide) (by decide +kernel)
  obtain ⟨tr,f⟩ := travel h.1 e renewed
  exact ⟨tr,bridge tr f⟩

theorem launch (h : Loaded x b 56 (payload true)) :
    trace x b 3 112 ∧ Pulse (run x 112) b := by
  have e : echo.holds x b := ⟨40,by decide,h.2.replace (by decide) (by decide +kernel)⟩
  have a := verified h.1 e emitted
  exact ⟨a.1,a.1.2.phase (by decide),a.2⟩

theorem late (h : Loaded x b 115 (word false true)) (j : Nat) :
    First x (b-41*↑j) (294+129*j) ∧ Pulse (run x (294+129*j)) (b-41*↑j) := by
  obtain ⟨u,v⟩ := cross h
  obtain ⟨f,g⟩ := launch v
  rw [show 294+129*j=53+(112+129*(j+1)) by omega]
  exact pass u j f g

def alternate := 0x41eb5e9faf8a94b3e9b253d17ce74a

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem recorded :
    inspect (fun _ z => z.testBit 51) 165 3 alternate=true := by decide +kernel

theorem shorter (b : Int) :
    Loaded (lay b 3 alternate) b 114 (word false true) ∧
    ¬Pulse (run (lay b 3 alternate) 165) (b+41) := by
  have a : Has (lay b 3 alternate) (b+1) 114 alternate := by
    intro i _;rw [upper]
  refine ⟨⟨lower _ _ _,a.replace (Nat.le_refl _) (by decide +kernel)⟩,?_⟩
  intro u
  obtain ⟨_,z,f,g⟩ := inspected recorded b
  have k := u.2 10 (by decide)
  rw [g,show b+41+1+↑(10:Nat)=b+1+↑(51:Nat) by omega,upper,f] at k
  contradiction

def Protects (n : Nat) := ∀ y d, Loaded y d n (word false true) →
  Pulse (run y 165) (d+41)

theorem minimum (n : Nat) : Protects n ↔ 115≤n := by
  constructor
  · intro h
    apply Nat.le_of_not_lt
    intro s
    obtain ⟨a,c⟩ := shorter 0
    exact c (h _ _ (a.take (by omega) (by simp [agree])))
  intro g y d a
  have u := (cross (a.take g (by simp [agree]))).2
  rw [show 165=53+112 by decide,run_add]
  exact (launch u).2

end Rule30.QueueVeto.Relay
