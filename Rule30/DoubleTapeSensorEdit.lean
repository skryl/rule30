import Rule30.DoubleTapeSensorByte

/-! Whenever the register is still active, one of four physical
sites is pivotal. No assumption on the sampled byte or on the
rest of the exterior is needed for this intervention. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver.Wave.Dispatch.Sensor
open Ruler Routing.Op Two.Feedback.Five
open Rule30.Plan.Packed (pack_bit)
set_option Elab.async false

def edit (x : Row) (i : Nat) := flip (run x 91617) (31+i)

def choose (v : Nat) : Fin 4 :=
  if accept (v ^^^ 1)≠accept v then 0 else
  if accept (v ^^^ 2)≠accept v then 1 else
  if accept (v ^^^ 4)≠accept v then 2 else 3

private theorem pivotal (v : Fin 256) :
    accept (v.val ^^^ 2^(choose v.val).val)=(!accept v.val) := by
  decide +revert +kernel

private theorem existsToggle (v : Nat) (l : v<256) :
    ∃ i : Fin 4, accept (v ^^^ 2^i.val)=(!accept v) :=
  ⟨choose v,pivotal ⟨v,l⟩⟩

variable {x : Row} {i : Nat}

theorem edit.single (x : Row) (i : Nat) :
    edit x i (31+i)=(!run x 91617 (31+i)) ∧
      ∀ j : Int, j≠31+i → edit x i j=run x 91617 j := by
  simp only [edit,flip,Direction.Cascade.force,if_pos rfl]
  exact ⟨rfl,fun _ ne => if_neg ne⟩

private theorem sampleEdit (x : Row) (lt : i<4) :
    byte (shift (edit x i) 22)=byte (probe x) ^^^ 2^i := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [byte,byte,pack_bit,Nat.testBit_xor,pack_bit,Nat.testBit_two_pow]
  rw [shift,probe,shift,show (9:Int)+j+22=31+j by omega]
  by_cases e : i=j
  · subst j
    rw [decide_eq_true (by omega),decide_eq_true rfl,(edit.single x i).1]
    simp
  rw [decide_eq_false e,(edit.single x i).2 _ (by omega),Bool.xor_false]

private theorem drift (y : Row) : Guarded.after (shift y 22) 56 78=run y 56 := by
  rw [Loop.moved,show (22:Int)+↑(56:Nat)-↑(78:Nat)=0 by decide]
  funext i
  rw [shift,Int.add_zero]

theorem Ready.edit (h : Ready x) (lt : i<4) :
    Ready (run (Sensor.edit x i) 56) ∧
    run (Sensor.edit x i) 56 0=(x 0 && accept (sample x 0 ^^^ 2^i)) := by
  have same (j : Int) (hi : j<9) : shift (Sensor.edit x i) 22 j=probe x j :=
    (Sensor.edit.single x i).2 _ (by omega)
  have l : LeftEq (shift (Sensor.edit x i) 22) (gate material) :=
    fun j hi => (same j (by omega)).trans (h.opening.2.1 j hi)
  have f : Fits (shift (Sensor.edit x i) 22) 0 9 (portWord (x 0)) :=
    fun j lt => (same _ (by omega)).trans (h.port j lt)
  have a := gate.byte l f
  rw [drift,sampleEdit x lt] at a
  rw [sample.physical,show atTurn x 0=x by rfl]
  exact ⟨⟨a.1,a.2.2⟩,a.2.1⟩

theorem Ready.pivotal (h : Ready x) (live : x 0=true) :
    ∃ i<4, Ready (run (Sensor.edit x i) 56) ∧
      run (Sensor.edit x i) 56 0=(!run x period 0) := by
  have small : sample x 0<256 := by rw [sample.physical];exact Sensor.byte.small _
  obtain ⟨i,b⟩ := existsToggle _ small
  have u : run x period 0=(x 0 && accept (sample x 0)) := by
    have e := h.byte 0
    rwa [atTurn,atTurn,show period*(0+1)=period by omega,show period*0=0 by omega,
        show run x 0=x by rfl] at e
  obtain ⟨a,r⟩ := h.edit i.isLt
  exact ⟨i.val,i.isLt,a,by rw [r,u,b,live,Bool.true_and,Bool.true_and]⟩

theorem Ready.branch (h : Ready x) (n : Nat) (a : Active x n) :
    ∃ i : Nat, i<4 ∧
      let z := flip (run x (period*n+91617)) (31+i)
      Ready (run z 56) ∧ run z 56 0=(!atTurn x (n+1) 0) ∧
        ((alarm false).fires (run z 56) ↔ (alarm true).fires (atTurn x (n+1))) := by
  obtain ⟨i,lt,r,v⟩ := (h.all n).pivotal ((h.active n).mpr a)
  have e : atTurn x (n+1)=run (atTurn x n) period := by
    rw [atTurn,Nat.mul_succ,run_add];rfl
  refine ⟨i,lt,?_⟩
  rw [run_add]
  change Ready (run (Sensor.edit (atTurn x n) i) 56) ∧ _
  refine ⟨r,by rw [e];exact v,?_⟩
  change (alarm false).fires (run (Sensor.edit (atTurn x n) i) 56) ↔ _
  rw [r.atZero,(h.all (n+1)).atZero,v,e]
  simp

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver.Wave.Dispatch.Sensor
