import Rule30.TwoFiveWrittenLoop

/-! Isolate the actual written bit. Changing that site alone
reverses the next command and changes the second write by one.
At a threshold pair the phase change persists on every return. -/
namespace Rule30.Two.Feedback.Five.Written.Loop
open Rotor.Front (shift)

variable {d : Loop} {x : Row} {e : Bool}

theorem Trace.measure (h : Trace d x e) :
    run x d.pivot d.origin=false ∧
    run x d.pivot (d.origin+3)=decide (d.a.cut<d.a.value x) ∧
    d.intervention x e d.origin=false ∧
    d.second x e 0=d.intervention x e (d.origin+3) := by
  have z := h.first.borrow
  have a := h.first.sensor
  rw [d.returned,shift,Int.zero_add] at z
  rw [d.returned,shift,Int.add_comm 3] at a
  refine ⟨z,a,?_,?_⟩
  · cases e <;> simp [intervention,Recurrent.toggle,show d.origin≠d.origin+3 by omega,z]
  rw [h.signal,← a]
  cases e <;> simp [intervention,Recurrent.toggle]

theorem intervention.only (d : Loop) (x : Row) (j : Int) :
    d.intervention x true j≠run x d.pivot j ↔ j=d.origin+3 :=
  Recurrent.toggle_one _ _ _

theorem Ready.changed (h : d.Ready x) :
    d.second x true 0=(!d.second x false 0) ∧
    let u := Stationary.value d.b.debit (d.second x false)
    let v := Stationary.value d.b.debit (d.second x true)
    if d.second x false 0 then u=v+1 else v=u+1 := by
  have a := trace h false
  have b := trace h true
  have e : d.second x true 0=(!d.second x false 0) := by rw [a.signal,b.signal];simp
  refine ⟨e,?_⟩
  have p := a.secondWrite.exactWrite
  have q := b.secondWrite.exactWrite
  rw [e] at q
  have gap (i j k : Nat) (v : Bool) (a : i+(!v).toNat=k) (b : j+(!(!v)).toNat=k) :
      if v then i=j+1 else j=i+1 := by
    cases v <;> simp at a b ⊢ <;> omega
  exact gap _ _ _ _ p q

theorem Ready.decoded (h : d.Ready x) (pos : 0<d.b.a) :
    let u := d.b.value (d.second x false)
    let v := d.b.value (d.second x true)
    if d.second x false 0 then u=v+1 else v=u+1 := by
  dsimp only
  rw [(trace h false).secondWrite.result,(trace h true).secondWrite.result,
    Cmd.amount,Cmd.amount,h.changed.1]
  cases d.second x false 0 <;> simp <;> omega

def Critical (d : Loop) := d.a.a=d.a.cut+1 ∧ d.b.a=d.b.cut+1

theorem Trace.critical (h : Trace d x e) (c : d.Critical) :
    d.done x e 0=(!(x 0 ^^ e)) := by
  have f (u : Cmd) (e : u.a=u.cut+1) (q : Bool) : u.pulse q=q := by
    rw [Cmd.pulse,Cmd.amount,e]
    cases q <;> simp
  rw [h.logic,f _ c.1,f _ c.2]

theorem Critical.returned (c : d.Critical) (h : d.Ready x) :
    run x d.period 0=(!x 0) := by
  rw [← d.normal,(trace h false).critical c,Bool.xor_false]

theorem Critical.phase (c : d.Critical) (h : d.Ready x) (i : Nat) :
    run (d.done x true) (d.period*i) 0=(!run x (d.period*(i+1)) 0) := by
  induction i with
  | zero =>
    rw [Nat.mul_zero,Rule30.run,Nat.zero_add,Nat.mul_one,c.returned h,(trace h true).critical c]
    simp
  | succ i ih =>
    have l : d.Ready (run (d.done x true) (d.period*i)) :=
      Guarded.Ready.live (trace h true).next d.ticks d.cells _
    have r : d.Ready (run x (d.period*(i+1))) := Guarded.Ready.live h d.ticks d.cells _
    rw [Nat.mul_succ d.period (i+1),Rule30.run_add x,c.returned r,
      Nat.mul_succ d.period i,Rule30.run_add (d.done x true),c.returned l,ih,Nat.mul_succ d.period i]

/-- Flip the actual high digit after any full number of periods.
Compare at a common later tick measured from that period's start. -/
theorem response (c : d.Critical) (q : Bool) (i j : Nat) :
    let y := run (d.input q) (d.period*i)
    let z := Recurrent.toggle (run y d.pivot) (d.origin+3)
    run z (d.period-d.pivot+d.period*j) 0=(!run y (d.period*(j+1)) 0) := by
  have f := c.phase (d.initial q i) j
  rw [d.physical,← Rule30.run_add] at f
  exact f

end Rule30.Two.Feedback.Five.Written.Loop
