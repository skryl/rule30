import Rule30.Quad.FunnelGate
import Rule30.Quad.FunnelPort

/-!
Every visit selects a physical source. A five-tick computation
makes the record. The register at home is reloaded directly from
that record, and the returned bit selects the next source.
-/
namespace Rule30.Quad.Funnel
open Motion (Left Tape)
open FiniteDriver (Machine)
open Shuttle (mark inward delay)
open ReturnMemory (departing Out)

def hops (n d : Nat) := 15+d+14*n
def slot (j : Int) (n d : Nat) := j+↑d+mark n+1
def arrival (n d : Nat) := 14+10*hops n d
def access (n d : Nat) := arrival n d+37
def record (n d : Nat) := access n d+5
def period (n d : Nat) := record n d+delay n

theorem clock (n d : Nat) : period n d=206+162*n+10*d := by
  unfold period record access arrival delay hops;omega

def observe (n : Nat) (v : Tape) := listen (gate (inward n v))
def load (n d : Nat) (v : Tape) := Flight.send (departing (observe n v) (hops n d))

def device (n d : Nat) :=
  (Adapter.driver Flight.block 28 14).comp
    ((MotionDriver.leave (hops n d)).comp
      ((MotionDriver.emit sensor).comp
        ((MotionDriver.emit first).comp
          ((MotionDriver.load [false]).comp
            ((MotionDriver.emit rest).comp (Shuttle.receiver n))))))

def wire (n d : Nat) := (device n d).source

theorem produces (n d : Nat) (v : Tape) : (device n d).run v=load n d v := by
  rw [device,Machine.combine,Adapter.feed_run,Machine.combine,MotionDriver.leave_ok,
    Machine.combine,MotionDriver.emit_ok,Machine.combine,MotionDriver.emit_ok,
    Machine.combine,MotionDriver.load_ok,Machine.combine,MotionDriver.emit_ok,Shuttle.receives]
  rfl

theorem fixed (n d : Nat) : load n d (wire n d)=wire n d := by
  have f : (device n d).delayed := fun _ _ => rfl
  rw [←produces]
  exact (device n d).fixed f

def Ready (x : Row) (j : Int) (n d : Nat) := Left x j (wire n d)
def Armed (x : Row) (j : Int) (n d : Nat) :=
  Left x (slot j n d) (gate (inward n (wire n d)))
def Cleared (x : Row) (j : Int) (n d : Nat) :=
  Left x (j+↑d+mark n) (inward n (wire n d))

def Guard (x : Row) (i : Int) :=
  x (i+1)=true → x (i+2)=false

def input (x : Row) (i : Int) := if x (i+1) then !x (i+3) else x (i+2)

variable {x : Row} {j i : Int} {n d : Nat}

theorem Guard.value (h : Guard x i) : Funnel.value x i=input x i := by
  rw [Funnel.value,choose,input]
  split
  · rename_i e
    rw [h e,Bool.false_or]
  rfl

variable {v : Tape}

theorem toBank (h : Left x j (load n d v)) :
    let y := run x (arrival n d)
    Left y (slot j n d) (observe n v) ∧
    Out y (slot j n d) (x (j+1)) := by
  obtain ⟨l,r⟩ := Flight.transmit h
  have z := r.advance (k:=hops n d) l (high _)
  rw [←run_add,show j-14+↑(hops n d)=slot j n d by unfold hops slot mark;omega] at z
  exact z

theorem toGate (h : Left x j (load n d v)) :
    let y := run x (access n d)
    let i := slot j n d
    Left y i (gate (inward n v)) ∧ y (i+1)=x (j+1) ∧ Guard y i := by
  have z := Funnel.arrive (toBank h).1 (toBank h).2
  rw [←run_add] at z
  exact ⟨z.1,z.2.1,fun e => z.2.2.1 (z.2.1.symm.trans e)⟩

theorem Ready.start (h : Ready x j n d) : Left x j (load n d (wire n d)) := by
  rw [fixed]
  exact h

theorem Ready.arrive (h : Ready x j n d) :
    let y := run x (arrival n d)
    Left y (slot j n d) (observe n (wire n d)) ∧
    Out y (slot j n d) (x (j+1)) := toBank h.start

theorem Ready.access (h : Ready x j n d) :
    let y := run x (Funnel.access n d)
    Armed y j n d ∧ y (slot j n d+1)=x (j+1) ∧ Guard y (slot j n d) := toGate h.start

theorem Armed.write (h : Armed x j n d) :
    Cleared (run x 5) j n d ∧ run x 5 (slot j n d)=value x (slot j n d) := by
  have u := execute h
  rw [show slot j n d-1=j+↑d+mark n by unfold slot;omega] at u
  exact ⟨u.1,u.2.1⟩

theorem Cleared.reload (h : Cleared x j n d) :
    Ready (run x (delay n)) (j+↑d) n d ∧ run x (delay n) (j+↑d+1)=x (slot j n d) :=
  Shuttle.home h

def answer (x : Row) (j : Int) (n d : Nat) :=
  input (run x (access n d)) (slot j n d)

theorem toRecord (h : Left x j (load n d v)) :
    Left (run x (record n d)) (j+↑d+mark n) (inward n v) ∧
    run x (record n d) (slot j n d)=answer x j n d := by
  obtain ⟨a,_,z⟩ := toGate h
  have u := execute a
  rw [show slot j n d-1=j+↑d+mark n by unfold slot;omega] at u
  rw [record,run_add]
  exact ⟨u.1,u.2.1.trans z.value⟩

/-- Both choices reach the same address and arbitrary continuation,
    including one prepared for a different bank or another operation. -/
theorem transfer (h : Left x j (load n d v)) :
    Left (run x (period n d)) (j+↑d) v ∧
    run x (period n d) (j+↑d+1)=answer x j n d := by
  obtain ⟨c,r⟩ := toRecord h
  have u := Shuttle.home c
  rw [period,run_add]
  exact ⟨u.1,u.2.trans r⟩

theorem Ready.write (h : Ready x j n d) :
    Cleared (run x (record n d)) j n d ∧
    run x (record n d) (slot j n d)=answer x j n d := toRecord h.start

theorem Ready.next (h : Ready x j n d) :
    Ready (run x (period n d)) (j+↑d) n d ∧
    run x (period n d) (j+↑d+1)=answer x j n d := transfer h.start

theorem Ready.answer (h : Ready x j n d) :
    let y := run x (Funnel.access n d)
    Funnel.answer x j n d=if x (j+1)
      then !y (slot j n d+3) else y (slot j n d+2) := by
  rw [Funnel.answer,input,h.access.2.1]

theorem Ready.reset (h : Ready x j n d) {y : Row} (k : Ready y j n d) :
    ∀ i<slot j n d, run x (record n d) i=run y (record n d) i := by
  intro i hi
  have e : i≤j+↑d+mark n := by unfold slot at hi;omega
  exact (Shuttle.cleared h.write.1 e).trans (Shuttle.cleared k.write.1 e).symm

end Rule30.Quad.Funnel
