import Rule30.TwoExpandSignalSeal

namespace Rule30.Two.Expand.Signal
open Motion Reflect ReturnMemory
variable {x : Row} {b : Bool} {y : Tape} {k n w z : Nat}

namespace Stop

theorem guard {j : Int} (p : Left x j y) (h : Matches y 16 z)
    (t i : Nat) (l : t≤i) (w : i+t<16) :
    run x t (j-i)=(evolves z t).testBit i := by
  induction t generalizing i with
  | zero => exact (p i).trans (h i w).symm
  | succ t ih =>
    rw [run,Rule30.step,show j-↑i-1=j-↑(i+1:Nat) by omega,
      show j-↑i+1=j-↑(i-1:Nat) by omega,ih (i+1) (by omega) (by omega),
      ih i (by omega) (by omega),ih (i-1) (by omega) (by omega)]
    simp [localRule,evolves,cycle,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_shiftLeft,
      Nat.testBit_shiftRight,show 1≤i by omega,Nat.add_comm]

set_option maxRecDepth 3000
private theorem two_left : Matches (route destination 2 0) 16 0xf363 := by
  apply leave_ok (turn_ok dest_ok) 2
  decide +kernel

private theorem reached : Matches (route destination 0 0) 16 0x1e83 := by
  apply turn_ok dest_ok
  decide +kernel

theorem exceptions {e : Bool} (h : Live x 0 b ((cmd (endpoint e)).load destination)) :
    run x 143 0=false ∧ run x 160 (-1)=true := by
  have v := h.send
  have a : (cmd (endpoint e)).gate.script.length=7 := by cases e <;> rfl
  rw [a] at v
  have u := (v.outbound 13 (by exact (by decide : 13≤15))).controller
  have d := (v.outbound 15 (Nat.le_refl _)).controller
  rw [←run_add] at u d
  have q := guard u two_left 6 6 (by decide) (by decide)
  have r := guard d reached 3 9 (by decide) (by decide)
  rw [←run_add] at q r
  exact ⟨q,r⟩

theorem terminal {e : Bool} (h : Live x 0 b ((cmd (endpoint e)).load destination))
    (t : Nat) (l : t<177) : ¬alarm.fires (run x t) ∧ ¬bell.fires (run x t) := by
  obtain ⟨p,u⟩ := test_end h (command_ok dest_ok _) (last e) l (by decide)
  refine ⟨p,?_⟩
  intro g
  rcases u g with q|q
  · have a := (bell_iff.mp g).1 0 (by decide)
    rw [show t=143 by omega] at a
    exact Bool.false_ne_true ((exceptions h).1.symm.trans a)
  have a := (bell_iff.mp g).1 1 (by decide)
  rw [show t=160 by omega] at a
  exact Bool.false_ne_true (a.symm.trans (exceptions h).2)

end Stop

end Rule30.Two.Expand.Signal
