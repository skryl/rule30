import Rule30.MotorLoopAlarm

/-! Compute the first positive time directly in the spacetime cone.
The infinite negative cases were proved separately by a closed class. -/
namespace Rule30.Quick.Seven.Library.Steer.Motor.Loop
open Packet Plan.Packed

private def compare (w : Nat) : Nat → Bool
  | 0 => w.testBit 0 ^^ w.testBit 137
  | n+1 => (w.testBit (n+1) == w.testBit (n+1+137)) && compare (update 1 w) n

private def window (x : Row) (n : Nat) :=
  pack (fun i => x (-137-↑n+↑i)) (2*n+138)

private theorem exact_cone {x : Row} {n w : Nat}
    (h : Has x (-137-↑n) (2*n+138) w) (checked : compare w n=true) :
    reports (run x n) ∧ ∀ t<n, ¬reports (run x t) := by
  induction n generalizing x w with
  | zero =>
    have l : w.testBit 0=x (-137) := by simpa using h 0 (by decide)
    have r : w.testBit 137=x 0 := by simpa using h 137 (by decide)
    rw [compare,l,r] at checked
    refine ⟨?_,fun t ht => by omega⟩
    change x (-137)≠x 0
    intro e
    simp [e] at checked
  | succ n ih =>
    rw [compare,Bool.and_eq_true,beq_iff_eq] at checked
    have l : w.testBit (n+1)=x (-137) := by
      rw [h _ (by omega),show -137-↑(n+1:Nat)+↑(n+1:Nat)=(-137:Int) by omega]
    have r : w.testBit (n+1+137)=x 0 := by
      rw [h _ (by omega),show -137-↑(n+1:Nat)+↑(n+1+137:Nat)=(0:Int) by omega]
    have stepH : Has (step x) (-137-↑n) (2*n+138) (update 1 w) := by
      have z := h.after (m:=2*n+138) 1 (by omega)
      rw [show -137-↑(n+1:Nat)+↑(1:Nat)=-137-(n:Int) by omega] at z
      exact z
    obtain ⟨yes,no⟩ := ih stepH checked.2
    rw [show n+1=1+n by omega,run_add]
    refine ⟨yes,?_⟩
    rintro (_|t) lt
    · exact fun hit => hit (l.symm.trans (checked.1.trans r))
    rw [show t+1=1+t by omega,run_add]
    exact no t (by omega)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem checked :
    compare (window (start 19 (args true false 0)) 351) 351=true := by decide +kernel

theorem first_report :
    let x := start 19 (args true false 0)
    reports (run x 351) ∧ ∀ t<351, ¬reports (run x t) := by
  apply exact_cone _ checked
  intro i hi
  rw [window,pack_bit,decide_eq_true hi,Bool.true_and]

end Rule30.Quick.Seven.Library.Steer.Motor.Loop
