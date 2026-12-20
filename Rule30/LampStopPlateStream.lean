import Rule30.LampStopPlateBand

/-!
One ordered stream of selected symbols, one independent block per
letter, two displays at the same addresses with different ages. No
branch of the observer depends on the computed scanning bit.
-/
namespace Rule30.LampStop.Plate
open Packet TritLatch DoubleRelay.Bobbin
open HiddenTile.Ivy.Fifo (Word)
open Shuttle.Switch (Live)
set_option Elab.async false
set_option maxHeartbeats 2800000

def tape (P : Word) (thin : Bool) (x : Row) (i : Bool) : Nat → Word
  | 0 => []
  | n+1 => band (run x 432) (width P (n+1)-2) i thin (capacity P) ++
      tape P thin (run x (216*pitch P)) (!i) n

def readAt (P : Word) (l : Nat) := 216*(pitch P*l)+2
def phaseAt (l : Nat) (thin : Bool) := if thin then 7+l%2 else 3
def display (x : Row) (P : Word) (l : Nat) (thin : Bool) : TrackSpool.Switch.Config P :=
  ⟨Weave.slot (run x (readAt P l) (origin 4+2+↑(phaseAt l thin))),tape P thin x false l⟩

variable {x : Row} {s : Fin 3} {i : Bool} {P w : Word}

theorem stream (h : Live x s (program P i w++terminate)) (e : P.length%2=0) (thin : Bool) :
    tape P thin x i w.length=
      Weave.input (if thin then TrackSpool.Switch.writes P false (phase i s) w
        else w.flatMap (Track.emit P)) := by
  induction w generalizing x s i with
  | nil => cases thin <;> rfl
  | cons b w ih =>
    rw [program,List.append_assoc] at h
    have a := readBlock h e thin
    rw [List.length_append,length,show terminate.length=4 from rfl,
      show pitch P+(pitch P*w.length+4)=width P (w.length+1) by
        unfold width;rw [Nat.mul_succ];omega] at a
    have q := h.skip
    rw [blockActs,blockSize] at q
    rw [List.length_cons,tape,a,ih q,(step i b s).1]
    cases thin <;> simp only [Bool.false_eq_true,↓reduceIte,TrackSpool.Switch.writes,
      List.flatMap_cons,Weave.input,List.flatMap_append]

theorem loaded (P w : Word) :
    Live ((code P).row w) 2 (program P false w++terminate) := Shuttle.Switch.start (loader P) w

theorem endState (P w : Word) :
    Has (run ((code P).row w) (216*(pitch P*w.length))) (origin 4) 16
      (trit.state (scan false 2 w)) := by
  have h := (loaded P w).skip.reg
  rw [length,acts] at h
  exact h

theorem finalBits (P w : Word) :
    Has (run ((code P).row w) (readAt P w.length)) (origin 4+2) 12
      (evolve (trit.state (scan false 2 w)) 2) := by
  have h := (endState P w).after (m:=12) 2 (by decide)
  rw [←run_add] at h
  exact h

theorem trigger (P w : Word) :
    run ((code P).row w) (readAt P w.length) (origin 4+4)=true ↔ clear w := by
  have c : ∀ s : Fin 3,(evolve (trit.state s) 2).testBit 2=true ↔ s=2 := by decide +kernel
  have h := finalBits P w 2 (by decide)
  rw [show origin 4+2+↑(2:Nat)=origin 4+4 by omega] at h
  rw [←h,c,silent,eq_self,true_and]

theorem phaseBits (P w : Word) (thin : Bool) :
    run ((code P).row w) (readAt P w.length) (origin 4+2+↑(phaseAt w.length thin))=
      if thin then TrackSpool.Switch.finish false w else false := by
  have a := finalBits P w (phaseAt w.length thin) (by unfold phaseAt;split <;> omega)
  have c : ∀ s : Fin 3,∀ f : Fin 2,∀ b : Bool,
      (evolve (trit.state s) 2).testBit (if b then 7+f.val else 3)=
        if b then phase (decide (f.val=1)) s else false := by decide +kernel
  rw [←a,phaseAt,c _ ⟨w.length%2,by omega⟩ thin]
  have d := carry false 2 w
  rw [Bool.false_xor,show phase false 2=false from rfl] at d
  rw [d]

theorem first (P w : Word) (e : P.length%2=0) :
    display ((code P).row w) P w.length false=substitution P w := by
  rw [display,stream (loaded P w) e,phaseBits]
  rfl

theorem second (P w : Word) (e : P.length%2=0) :
    display ((code P).row w) P w.length true=thinning P w := by
  rw [display,stream (loaded P w) e,phaseBits]
  rfl

theorem result (P w : Word) (e : P.length%2=0) :
    let x := (code P).row w
    display x P w.length false=substitution P w ∧
    display x P w.length true=thinning P w ∧
    (∀ t,pulse.fires (run x t) ↔ date P w.length≤t ∧
      (t-date P w.length)%17=0 ∧ clear w) ∧
    (pulse.eventually x ↔ clear w) :=
  ⟨first _ _ e,second _ _ e,train _ _,detects _ _⟩

end Rule30.LampStop.Plate
