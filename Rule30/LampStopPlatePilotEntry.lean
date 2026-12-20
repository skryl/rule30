import Rule30.LampStopPlatePilotPulse

/-!
The same live switch occurs at the beginning of every selected
letter. Entering with no ones yet and entering with the same scan
phase but live occupy distinct trits. A single generated bit can
switch between those histories without changing the scan phase.
-/
namespace Rule30.LampStop.Plate.Pilot
open Packet TritLatch DoubleRelay.Bobbin
open HiddenTile.Ivy.Fifo (Word)
open Shuttle.Switch (Live patch shift patchShift patchAfter patchOnly)
set_option Elab.async false
set_option maxHeartbeats 2600000

def mode (i live : Bool) : Fin 3 := if live then stateBit i else 2
def pre (i : Bool) : Commands := if i then [0] else []
def post (i : Bool) : Commands := if i then [] else [0]
def body (P : Word) (i b : Bool) :=
  pack (Track.emit P b) (capacity P) ++ (paint (!i) ++ select i b)
def remaining (P : Word) (i b : Bool) (w : Word) :=
  body P i b ++ (program P (!i) w++terminate)
def rest (P : Word) (i b : Bool) (w : Word) := post i ++ remaining P i b w
def finalIndex (i : Bool) (w : Word) := i ^^ decide (w.length%2=1)
def elapsed (i : Bool) := 216*(pre i).length

variable {x : Row} {i b active : Bool} {P w a : Word} {u : Commands}

theorem width (i : Bool) : (pre i).length+1+(post i).length=2 := by cases i <;> rfl

theorem paintSplit (i : Bool) : paint i=pre i++(1::post i) := by cases i <;> rfl

theorem prep (i active : Bool) : trit.execute (mode i active) (pre i)=state active := by
  cases i <;> cases active <;> rfl

theorem reset (i active : Bool) : trit.execute (stateBit (!active)) (post i)=label i (mode i active) := by
  cases i <;> cases active <;> rfl

theorem same (i active : Bool) : phase i (mode i active)=i := by
  cases i <;> cases active <;> rfl

theorem split (P : Word) (i b : Bool) (w : Word) :
    program P i (b::w)++terminate=pre i++(1::rest P i b w) := by
  simp only [program,block,paintSplit i,rest,remaining,body,List.append_assoc,List.cons_append]

theorem arm (h : Live x (mode i active) (program P i (b::w)++terminate)) :
    Live (run x (elapsed i)) (state active) (1::rest P i b w) := by
  rw [split] at h
  have q := h.skip
  rw [prep] at q
  exact q

theorem ends (P : Word) (i b active : Bool) (w : Word) :
    trit.execute (stateBit (!active)) (rest P i b w)=
      stateBit (decide (scan i (mode i active) (b::w)=2)) := by
  have e := acts P (mode i active) i (b::w)
  have d : trit.execute (mode i active) (program P i (b::w)++terminate)=
      stateBit (decide (scan i (mode i active) (b::w)=2)) := by
    rw [Machine.execute_append,e,classify]
  rw [split,Machine.execute_append,prep,show
      trit.execute (state active) (1::rest P i b w)=
        trit.execute (stateBit (!active)) (rest P i b w) by cases active <;> rfl] at d
  exact d

theorem continueAt (h : Live x (stateBit (!active)) (rest P i b w)) :
    Live (run x (216*(post i).length)) (label i (mode i active)) (remaining P i b w) := by
  rw [rest] at h
  rw [←reset]
  exact h.skip

theorem nextEntry (h : Live x (label i (mode i active)) (remaining P i b w)) :
    Live (run x (216*(body P i b).length)) (next i b (mode i active))
      (program P (!i) w++terminate) := by
  rw [remaining] at h
  have q := h.skip
  have r := blockActs P (mode i active) i b
  rw [show block P i b=paint i++body P i b from rfl,Machine.execute_append,←label] at r
  rw [r] at q
  exact q

theorem append (P : Word) (i : Bool) (a w : Word) :
    program P i (a++w)=program P i a ++ program P (finalIndex i a) w := by
  induction a generalizing i with
  | nil => cases i <;> rfl
  | cons b a ih =>
    rw [List.cons_append,program,ih,program,List.append_assoc,finalIndex,finalIndex,List.length_cons,←count]

theorem zeroPrefix (h : clear a) (P : Word) (w : Word) :
    Live (run ((code P).row (a++w)) (216*(pitch P*a.length))) (mode (finalIndex false a) false)
      (program P (finalIndex false a) w++terminate) := by
  have d := loaded P (a++w)
  rw [append,List.append_assoc] at d
  have q := d.skip
  rw [length,acts,(silent _ _ _).mpr ⟨rfl,h⟩] at q
  exact q

end Rule30.LampStop.Plate.Pilot
