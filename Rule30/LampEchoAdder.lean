import Rule30.LampEchoAdderControl

/-!
The same stationary detector gives the sum at 4343 and the carry
at 4423. The first carry signal is also visible, complemented, at
site five at 4343. The comparison theorem concerns use of the earlier
OR copy. Equality of Boolean values at two dates alone does not
prove transport from one occurrence to the other.
-/
namespace Rule30.Quick.LampEcho.Adder

set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000

variable (a b : Bool) (u : Nat)

theorem sum :
    let y := start a b u
    run y 4343 3=(!(a || b)) ∧ run y 4343 5=(!(a && b)) ∧
    (LampRelay.literal.fires (run y 4343) ↔ (a ^^ b)=true) ∧
    run y 4344 3=(a || b) ∧ run y 4344 4=(a ^^ b) ∧
    Beat (run y 4343) (!(a ^^ b)) ∧
    run y 4351 1=(!(a ^^ b)) ∧ run y 4351 2=(!(a ^^ b)) := by
  obtain ⟨c,d,e,f,h,_⟩ := second a b u (a || b)
  rw [actual] at c d e f h
  rw [←run_add] at e f
  rw [show ((a || b) && (a && b))=(a && b) by cases a <;> cases b <;> decide] at d
  rw [show ((a || b) && !(a && b))=(a ^^ b) by cases a <;> cases b <;> decide] at f h
  have w := h.copies
  rw [←run_add] at w
  exact ⟨c,d,h.literal.trans (by cases a <;> cases b <;> decide),e,f,h,w⟩

theorem positiveSum :
    let y := start a b u
    (LampRelay.literal.fires (run y 4351) ↔ (a ^^ b)=false) ∧
    run y 4359 1=(a ^^ b) ∧ run y 4359 2=(a ^^ b) := by
  let x := word (seed a b u) 11
  have h : Ready x := (ready a b u).stable 11
  have p : Five x (!(a ^^ b)) (!(a ^^ b)) false (a ^^ b) true :=
    (verified a b u false).2.2.2.2.1
  obtain ⟨q,_,c,d,e⟩ := p
  have z : run (start a b u) 4351=row x := boundary a b u 11
  have r : enable (Quick.next x)=(a ^^ b) := by
    rw [h.update]
    unfold enable operand
    rw [q,c,d,e]
    cases a <;> cases b <;> decide
  dsimp only
  rw [show 4359=4351+8 by decide,run_add,z,h.pass,LampRelay.decoded h]
  refine ⟨?_,r,h.next.1.trans r⟩
  unfold LampNand.transferOf transfer enable augend addend
  rw [q,c,d,e]
  cases a <;> cases b <;> decide

theorem carry :
    let y := start a b u
    let r := run y 4423
    r 1=(a || b) ∧ r 2=(a || b) ∧ r 3=false ∧ r 4=(a ^^ b) ∧ r 5=(!(a ^^ b)) ∧
    (LampRelay.literal.fires r ↔ (a && b)=true) ∧
    (Quick.alarm.fires (run y 4430) ↔ (a && b)=true) ∧
    run y 4431 1=(!(a && b)) ∧ run y 4431 2=(!(a && b)) := by
  let x := word (seed a b u) 20
  have h : Ready x := (ready a b u).stable 20
  have p : Five x (a || b) (a || b) false (a ^^ b) (!(a ^^ b)) :=
    (verified a b u false).2.2.2.2.2
  obtain ⟨q,k,c,d,e⟩ := p
  have z : run (start a b u) 4423=row x := boundary a b u 20
  have r : enable (Quick.next x)=(!(a && b)) := by
    rw [h.update]
    unfold enable operand
    rw [q,c,d,e]
    cases a <;> cases b <;> decide
  have m : LampNand.transferOf false x=true ↔ (a && b)=true := by
    unfold LampNand.transferOf transfer enable augend addend
    rw [q,c,d,e]
    cases a <;> cases b <;> decide
  dsimp only
  rw [show 4430=4423+7 by decide,show 4431=4423+8 by decide,
    run_add _ 4423 7,run_add _ 4423 8,z,h.pass,LampRelay.decoded h,h.readout]
  exact ⟨q,k,c,d,e,m,
    (and_iff_right (by decide : 7%8=7)).trans ((LampNand.zero_iff _).symm.trans m),
    r,h.next.1.trans r⟩

theorem carryTime (p : (a || b)=true) :
    LampLoop.Branch (run (start a b u) 4423) (a ^^ b) := by
  have f : LampLoop.Pair (word (seed a b u) 20) (a ^^ b) := by
    have q := (verified a b u false).2.2.2.2.2
    rw [p] at q
    exact q
  rw [show 4423=4263+8*20 by decide,boundary]
  exact LampLoop.branch f.ready f.transfers

/-- If carry is zero, changing just the physical OR copy reverses the
later sum hit. Carry one blocks both settings. -/
theorem depends (v : Bool) :
    LampRelay.literal.fires (run (set (run (start a b u) 4327) 1 v) 16) ↔
      v=true ∧ (a && b)=false :=
  (second a b u v).2.2.2.2.2

theorem halfAdder (w : List Bool) :
    let y := (LampRelay.code 0 15).row (a::b::w)
    (LampRelay.literal.fires (run y 4343) ↔ (a ^^ b)=true) ∧
    (LampRelay.literal.fires (run y 4423) ↔ (a && b)=true) := by
  dsimp only
  rw [encoded]
  exact ⟨(sum a b (Seven.Jump.saved w)).2.2.1,(carry a b (Seven.Jump.saved w)).2.2.2.2.2.1⟩

end Rule30.Quick.LampEcho.Adder
