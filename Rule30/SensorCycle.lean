import Rule30.SensorInput

/-!
Read an evolving seven-cell word at one location. The resulting bit
chooses the fork, then feeds a gate and an outward flight. The two
choices of gate implement repeated sensing or a latch.
-/
namespace Rule30.Sensor
open Motion ReturnMemory Reflect
open FiniteDriver (Machine)

def move (a : Bool) (y : Tape) := (Gate.test a).load (departing y 32)
def load (a : Bool) (y : Tape) := sensor (Fork.tape (move a y))

def device (a : Bool) : Machine :=
  (MotionDriver.emit expose).comp ((MotionDriver.load pad).comp
    ((MotionDriver.emit readout).comp ((Fork.compile Fork.script).comp
      ((MotionDriver.approach 1).comp ((MotionDriver.gate (Gate.test a)).comp
        (MotionDriver.leave 32))))))

theorem device_ok (a : Bool) (y : Tape) : (device a).run y=load a y := by
  rw [device,Machine.combine,MotionDriver.emit_ok,Machine.combine,MotionDriver.load_ok,
    Machine.combine,MotionDriver.emit_ok,Machine.combine,Fork.compile_ok,
    Machine.combine,MotionDriver.approach_ok,Machine.combine,MotionDriver.gate_ok,
    MotionDriver.leave_ok]
  rfl

theorem delayed (a : Bool) : (device a).delayed := by intro a b;rfl

def wire (a : Bool) := (device a).source

theorem fixed (a : Bool) : load a (wire a)=wire a := by
  rw [←device_ok]
  exact (device a).fixed (delayed a)

theorem head (a : Bool) : wire a 0=true := by rw [←fixed];rfl

structure Ready (x : Row) (a b : Bool) : Prop where
  left : Left x 0 (wire a)
  data : Out x 0 b

variable {x : Row} {a b : Bool}

theorem Ready.control (p : Ready x a b) : Left x 0 (load a (wire a)) := by
  rw [fixed]
  exact p.left

theorem Ready.read (p : Ready x a b) : run x 6 1=event x 0 := by
  have h := sample_eq (y:=Fork.tape (move a (wire a))) p.control p.data
  exact h

theorem Ready.on (p : Ready x a true) : event x 0=true := by
  have h := high (y:=Fork.tape (move a (wire a))) p.control p.data
  exact p.read.symm.trans h

theorem Ready.incoming (p : Ready x a b) :
    Live (run x 22) (-12) (!(event x 0)) (Fork.tape (move a (wire a))) := by
  have h := sense p.control p.data
  rw [sample_eq p.control p.data] at h
  exact h

theorem Ready.branch (p : Ready x a b) :
    Fork.Mid (run x 36) (-19) (!(event x 0)) (move a (wire a)) := by
  have h := Fork.select p.incoming
  rw [←run_add] at h
  exact h

theorem Ready.written (p : Ready x a b) :
    Live (run x 46) (-25) (event x 0) (move a (wire a)) := by
  have h := p.branch.resume
  rw [←run_add,Bool.not_not] at h
  exact h

theorem Ready.trigger (p : Ready x a b) : run x 46 (-28)=a ∧ run x 46 (-24)=event x 0 := by
  have h := Reflect.trigger (a:=a) (y:=departing (wire a) 32) p.written.left
  exact ⟨h,p.written.read⟩

theorem Ready.outgoing (p : Ready x a b) :
    Left (run x 53) (-32) (departing (wire a) 32) ∧ Out (run x 53) (-32) (a && event x 0) := by
  have h := Reflect.turn (g:=Gate.test a) p.written.data p.written.left
  have e : (Gate.test a).send (event x 0)=(a && event x 0) := by
    cases a <;> cases event x 0 <;> rfl
  rw [←run_add,e] at h
  exact h

theorem Ready.flight (p : Ready x a b) (i : Nat) (hi : i<32) :
    run x (53+(10*i+2)) (-31+↑i)=(a && event x 0) := by
  obtain ⟨q,r⟩ := p.outgoing
  have left := q
  rw [show 32=32-i+i by omega,departing_add] at left
  have v := r.advance left (departing_head (head _) _)
  rw [show 32-i=32-i-1+1 by omega,departing] at v
  rw [run_add,run_add,show -31+(i:Int)= -32+i+1 by omega]
  exact v.2.value v.1

theorem Ready.next (p : Ready x a b) : Ready (run x 373) a (a && event x 0) := by
  have h := p.outgoing.2.advance p.outgoing.1 (head a)
  rw [←run_add,show -32+↑(32:Nat)=(0:Int) by decide] at h
  exact ⟨h.1,h.2⟩

theorem Ready.feedback (p : Ready x a b) :
    run x 46 (-24)=run x 6 1 ∧
    (∀ i : Nat, i<32 → run x (55+10*i) (-31+↑i)=(run x 46 (-28) && run x 46 (-24))) ∧
    Out (run x 373) 0 (run x 46 (-28) && run x 46 (-24)) := by
  rw [p.read,p.trigger.1,p.trigger.2]
  refine ⟨rfl,?_,p.next.data⟩
  intro i hi
  rw [show 55+10*i=53+(10*i+2) by omega]
  exact p.flight i hi

end Rule30.Sensor
