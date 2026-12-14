import Rule30.QuickLibraryPulseLoopSelect

/-!
A positive write always suppresses a second *high* physical sample
in the next probe. Both operations, including the disabled one, occur
on the ordinary orbit.
-/
namespace Rule30.Quick.Seven.Library.Pulse.Loop
open Packet

variable {w u : Nat} {b : Bool}

private theorem response_high (h : w%4096=u)
    (ok : Steer.Cone.test 64 (Cmd.probe.input u) 12 51=true)
    (out : sense u=true) : sense w=true := by
  let p : Watched.Control.Rail := fun _ => false
  let x := seed p (Cmd.probe.input w)
  have a : Has x 0 64 (Cmd.probe.input u) := by
    intro i hi
    rw [←h,show 4096=2^12 by decide,←Cmd.low,Nat.testBit_mod_two_pow,
      decide_eq_true hi,Bool.true_and]
    exact (seed_data p _ i).symm
  have e := Steer.Cone.sound a ok 50 (by decide)
  exact ((seed_data p _).after 12 50).symm.trans (e.symm.trans out)

theorem Primed.high (h : Primed w) : sense w=true := by
  rcases h with e|e|e <;> exact response_high e (by decide +kernel) (by decide +kernel)

theorem Reg.suppress (h : Reg b w) (pos : (Cmd.probe.next w).testBit 2=true) :
    sense (Cmd.probe.next w)=true ∧ (Cmd.probe.next (Cmd.probe.next w)).testBit 2=false := by
  refine ⟨(h.primed pos).high,?_⟩
  have e := h.next .probe
  rw [←e.bit,pos] at e
  rw [(e.next .probe).bit]
  simp [Cmd.out]

theorem reuse (h : Reg b w) (k : Nat) :
    let x := start scanner w
    let t := 52*k
    run x (t+26) 2=true →
    run x (t+52) 2=true ∧ run x (t+64) 10=true ∧
      run x (t+78) 2=false ∧ run x (t+104) 2=false := by
  intro x t initial
  have a := feedback scanner h k rfl
  have d : run x (t+52) 2=true := a.2.2.trans initial
  have e := running scanner h (k+1)
  rw [Nat.mul_succ] at e
  have c : control scanner w (k+1)=true := e.control.symm.trans d
  have high : (Cmd.probe.next (word scanner w k)).testBit 2=true := c
  have both := (h.repeated scanner k).suppress high
  have sample := e.probe.1.trans both.1
  have f := (feedback scanner h (k+1) rfl)
  simp only [Nat.mul_succ,Nat.add_assoc,←run_add] at sample f
  have z : run x (t+78) 2=false := by
    have g : run x (t+78) 2=(!run x (t+52) 2 && run x (t+64) 10) := f.1
    rw [g,d,Bool.not_true,Bool.false_and]
  exact ⟨d,sample,z,f.2.2.trans z⟩

end Rule30.Quick.Seven.Library.Pulse.Loop
