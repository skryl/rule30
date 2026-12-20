import Rule30.BobbinLogicTailSwitchAlarm
import Rule30.GridRevisitPhaseWheelRaw

/-! The register, its independent operand and the final result occur
as ordinary cells on the same Rule 30 orbit as the all-time alarm.
The two intermediate bits are active low. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Switch.Nest.Alarm
open Grid.Revisit.PhaseCounter
set_option Elab.async false
set_option maxRecDepth 18000

private theorem raw (i : Fin 4) (u v : List Wheel.Op) (h : 0<v.length) :
    let x := Wheel.install i (u++v)
    let y := Rule30.run x (2647*u.length)
    let j := Wheel.origin (Wheel.steps (u++v)) v.length
    Wheel.Raw.Shows y j (Wheel.execute u i) := by
  obtain ⟨a,b⟩ := Wheel.through i u v
  cases v with
  | nil => contradiction
  | cons z v =>
    simp only [Wheel.west,Wheel.tape] at b
    exact (Wheel.Raw.active a b).shows

theorem split (u v : List Instruction) (a : Instruction) :
    code (u++a::v) = (code u++firstHalf a.operand) ++ (secondHalf a.gate++code v) := by
  rw [append]
  simp only [code,List.flatMap_cons,List.append_assoc]

def site (n m : Nat) := Wheel.origin (duration n) m+33

theorem before (u v : List Instruction) (a : Instruction) (b : Bool) :
    let z := u++a::v
    Rule30.run (row z b) (42352*u.length+35) (site z.length (16*(v.length+1))+1)=
      (!fold u b) := by
  have h := raw (reg b) (code u) (code (a::v)) (by rw [size,List.length_cons];omega)
  dsimp only [Wheel.Raw.Shows] at h
  rw [←append,cost,size,size,List.length_cons,agreement] at h
  have p := h.2
  rw [←Rule30.run_add,show 2647*(16*u.length)=42352*u.length by omega,
    show (reg (fold u b)).val.testBit 0=fold u b by cases fold u b <;> rfl] at p
  dsimp only [row,site]
  rw [show ∀j : Int,j+33+1=j+34 by intro;omega]
  exact p

theorem pair (u v : List Instruction) (a : Instruction) (b : Bool) :
    let z := u++a::v
    let j := site z.length (8+16*v.length)
    let y := Rule30.run (row z b) (42352*u.length+21211)
    y j=(!fold u b) ∧ y (j+1)=(!a.operand) := by
  have h := raw (reg b) (code u++firstHalf a.operand) (secondHalf a.gate++code v)
    (by rw [List.length_append,secondHalf,Wheel.size];omega)
  dsimp only [Wheel.Raw.Shows] at h
  rw [←split,List.length_append,List.length_append,cost,size,size,execute_append,
    agreement,firstHalf,secondHalf,Wheel.size,Wheel.size,Wheel.correct,loaded] at h
  have t : 2647*(16*u.length+8)+35=42352*u.length+21211 := by omega
  rw [←Rule30.run_add,t,show (joint (fold u b) a.operand).val.testBit 1=fold u b by
    cases fold u b <;> cases a.operand <;> rfl,
    show (joint (fold u b) a.operand).val.testBit 0=a.operand by
    cases fold u b <;> cases a.operand <;> rfl] at h
  dsimp only [row,site]
  rw [show ∀j : Int,j+33+1=j+34 by intro;omega]
  exact h

theorem output (v : List Instruction) (b : Bool) :
    Rule30.run (row v b) (42352*v.length+1393) (Dock.port (duration v.length)+1542)=
      fold v b := by
  obtain ⟨h,r⟩ := Wheel.through (reg b) (code v) []
  rw [List.append_nil] at h r
  have e := (Wheel.reports (n:=0) h r).1
  rw [←Rule30.run_add,cost,size,agreement,show 2647*(16*v.length)+(2647*0+1393)=
    42352*v.length+1393 by omega] at e
  exact e.trans (by cases fold v b <;> rfl)

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Switch.Nest.Alarm
