import Rule30.LampStopPlatePilotStatus

/-! Once the control packet has passed, both the ordinary and
modified rows regain the same command invariant. Every slot from
there forwards gives the same X tape for the two histories. -/
namespace Rule30.LampStop.Plate.Pilot
open Packet TritLatch DoubleRelay.Bobbin
open HiddenTile.Ivy.Fifo (Word)
open Shuttle.Switch (Live patch shift patchAfter)
set_option Elab.async false
set_option maxHeartbeats 3000000

def checkpoint (P : Word) (k : Nat) := 216*(pitch P*k)
def readout (P : Word) (i thin : Bool) (y : Nat → Row) : Nat → Word
  | 0 => []
  | n+1 => band (y 432) (Plate.width P (n+1)-2) i thin (capacity P) ++
      readout P (!i) thin (shift y (216*pitch P)) n

def viewed (x : Nat → Row) (P : Word) (l : Nat) (thin : Bool) : TrackSpool.Switch.Config P :=
  ⟨Weave.slot (x (readAt P l) (origin 4+2+↑(phaseAt l thin))),readout P false thin x l⟩

variable {x r : Row} {y z : Nat → Row} {P w a : Word} {i b active : Bool}

theorem streamEq (P : Word) (x : Row) (n : Nat) (i thin : Bool) :
    readout P i thin (run x) n=tape P thin x i n := by
  induction n generalizing i x with
  | zero => rfl
  | succ n ih => rw [readout,tape,Shuttle.Switch.stepShift,ih]

theorem displayEq (x : Row) (P : Word) (n : Nat) (thin : Bool) :
    viewed (run x) P n thin=display x P n thin := by rw [viewed,display,streamEq]

theorem afterPaint (h : clear a) (P : Word) (b : Bool) (w : Word) :
    let i := index a.length
    let x := (code P).row (a++b::w)
    let y := set x P a.length w.length
    let t := checkpoint P a.length+432
    Live (run x t) (label i (mode i false)) (remaining P i b w) ∧
    Live (y t) (label i (mode i true)) (remaining P i b w) := by
  have p := width (index a.length)
  have q := continueAt (active:=false) (ordinary (beginAt h P b w))
  have e := continueAt (active:=true) (switch h P b w)
  have stamp : start P a.length+216+216*(post (index a.length)).length=
      checkpoint P a.length+432 := by unfold start elapsed checkpoint;omega
  rw [←run_add,←run_add,←Nat.add_assoc,stamp] at q
  rw [set,←patchAfter _ _ _ _ (by unfold time;omega),shift,stamp] at e
  exact ⟨q,e⟩

theorem here (h : Live x (label i (mode i active)) (remaining P i b w)) (thin : Bool) :
    band x (Plate.width P (w.length+1)-2) i thin (capacity P)=
    Weave.input (material P (Track.emit P b) i thin) := by
  rw [remaining,body,List.append_assoc] at h
  have q := record h (enough P b) P i thin
  rw [List.length_append,List.length_append,paintSize,size,List.length_append,length,
    show terminate.length=4 from rfl,(color _ _).1,same,
    show 4*capacity P+(2+5+(pitch P*w.length+4))=Plate.width P (w.length+1)-2 by
      rw [Plate.width,Nat.mul_succ];unfold pitch;omega] at q
  exact q

theorem cost (P : Word) (i b : Bool) : 432+216*(body P i b).length=216*pitch P := by
  simp only [body,List.length_append,packSize,paintSize,size,pitch];omega

theorem resume (h : clear a) (P : Word) (b : Bool) (w : Word) :
    let i := index a.length
    let x := (code P).row (a++b::w)
    let y := set x P a.length w.length
    let t := checkpoint P (a.length+1)
    Live (run x t) (next i b (mode i false)) (program P (!i) w++terminate) ∧
    Live (y t) (next i b (mode i true)) (program P (!i) w++terminate) := by
  obtain ⟨q,e⟩ := afterPaint h P b w
  have c := nextEntry q
  have d := nextEntry e
  have p : time P a.length≤checkpoint P a.length+432 := by
    have := width (index a.length)
    unfold time start elapsed checkpoint;omega
  have s : checkpoint P a.length+432+216*(body P (index a.length) b).length=
      checkpoint P (a.length+1) := by
    rw [Nat.add_assoc,cost,checkpoint,checkpoint,Nat.mul_succ,Nat.mul_add]
  rw [←run_add,s] at c
  rw [set,←patchAfter _ _ _ _ p,shift,s] at d
  exact ⟨c,d⟩

theorem past (a : Word) (P : Word) (b : Bool) (w : Word) {t : Nat}
    (l : checkpoint P a.length+432≤t) :
    let x := (code P).row (a++b::w)
    let y := set x P a.length w.length
    shift y t=run (y t) := by
  have := width (index a.length)
  exact patchAfter _ _ _ _ (by unfold time start elapsed;unfold checkpoint at l;omega)

end Rule30.LampStop.Plate.Pilot
