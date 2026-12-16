import Rule30.PentaTollEastStrikeGridQuint
import Rule30.PentaTollEastStrikeGridSparse

/-! A fifth packet separates the final zero from the empty queue.
Both transitions write the same empty code. Only the latter emits.
All five launch phases stay distinct through the second launch. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Fifo.Drain
open HiddenTile
open ForwardLoom.B75
open Routing.Op (Pins)
open Two.Feedback.Five (Held)
set_option Elab.async false
set_option maxHeartbeats 20000000
set_option maxRecDepth 650

def front := Memory.runOps [0,0,0,3,1,3,7,5]
def back : List Strike.Cmd :=
  [(0,36),(0,21)] ++ List.replicate 15 (0,0) ++ Memory.runOps [0,0,0,6,1,2,7,5]
def path (y : Row) :=
  Quint.primary (Strike.pack front (marker (Strike.pack back y)))

def nextPacket (i : Quint.Label) : Quint.Label := [3,1,0,2,1][i.val]!
def secondPhase (i : Quint.Label) :=
  Meter.rotated 7 (Strike.execute front (Memory.start (Quint.phase i)))

theorem lengths : Strike.elapsed front=98296 ∧ Strike.elapsed back=311336 :=
  by decide +kernel

theorem phases (i : Quint.Label) :
    (Quint.phase i=0 ↔ Quint.high i=true) ∧ (secondPhase i=0 ↔ Quint.high i=true) ∧
      Strike.execute back (Memory.start (secondPhase i))=finalPhase (nextPacket i) :=
  by decide +revert +kernel

theorem distinct (i j : Quint.Label) : secondPhase i=secondPhase j ↔ i=j :=
  by decide +revert +kernel

/-- The report-mode station sends the terminal zero to physical
packet 1 on the East flight. Its landing is the extra label 4.
The empty queue instead goes to packet 3 and lands at label 1. -/
def card : Station.Card :=
  ⟨.report,fun p => if p.2 then (if p.1 then 0 else 2) else (if p.1 then 3 else 1),false⟩
def load (y : Row) := East.circuit false card.slot (path (finish y))
def digit (i : StrikePort.Digit) (b : Bool) : Quint.Label :=
  if i=0 then 4 else StrikePort.state (Bell.digit i b)
def empty (i : StrikePort.Digit) := decide (i=2)

theorem layout (i : StrikePort.Digit) (b : Bool) :
    nextPacket (digit i b)=Bell.packet (advance i b) ∧
    Quint.high (digit i b)=empty i ∧
    (empty i=true ↔ contents i=[]) :=
  by decide +revert +kernel

theorem launch (i : StrikePort.Digit) :
    Carries card.slot (Bell.packet i) (card.dest (Bell.args i)) := by
  have d : ∀j,card.mode.addr (Bell.args j)=Bell.packet j := by decide +kernel
  rw [←d]
  intro x y h
  exact Station.Card.ordinary (c:=card) (p:=Bell.args i) rfl h

variable {x y : Row} {j : Quint.Label} {i : StrikePort.Digit} {n : Nat}

theorem loadPins (h : Pins x n y) : Pins (load x) (524288+n) (load y) := by
  have r := East.supplyPins (direct:=false) card.slot (Quint.primaryPins
    (packPins front (markerPins (packPins back (finishPins h)))))
  rw [lengths.1,lengths.2,show 69537+(14915+(98296+(14915+(311336+(15289+n)))))=524288+n
    by omega] at r
  exact r

theorem read (h : Held x (East.circuit false card.slot y) (Bell.packet i)) :
    Held (run x 69537) y (digit i (run x 69108 168)) := by
  by_cases l : i=1
  · subst i
    have c : Carries card.slot (Bell.packet 1) 2 := launch 1
    obtain ⟨_,_,b,r⟩ := East.reading (direct:=false) (y:=y) c h
    have e : ∀v,East.emit false v=digit 1 v := by decide +kernel
    rw [←b,e] at r
    exact r
  have r := East.round (direct:=false) (y:=y) (launch i) h
  have e : ∀k, k≠1 → ∀u v,East.output false (card.dest (Bell.args k)) u=digit k v :=
    by decide +kernel
  rw [e i l _ (run x 69108 168)] at r
  exact r

theorem route (h : Held x (path y) j) :
    run x 19 (-8)=Quint.high j ∧ Window x (Quint.high j) ∧ Sparse.Zone x (Quint.high j) ∧
    Holly.Held (run x 439462) y (finalPhase (nextPacket j)) := by
  let z := Strike.pack back y
  have f : Quint.Loaded x (target (Strike.pack front (marker z))) j := h
  have g : Memory.Launch x (Strike.pack front (marker z)) (Quint.phase j) :=
    ⟨by decide,f.launch⟩
  have a := Memory.train (cs:=front) (y:=marker z) g
  have s := Sparse.train (cs:=front) (y:=marker z) g
  rw [lengths.1,(phases j).1] at a s
  have w : Memory.Launch (run x 113211) (Strike.pack back y) (secondPhase j) :=
    Memory.second (y:=z) a.2
  have b := Memory.train (cs:=back) (y:=y) w
  have t := Sparse.train (cs:=back) (y:=y) w
  rw [lengths.2,(phases j).2.1,(phases j).2.2,←run_add,←run_add] at b
  rw [lengths.2,←run_add] at t
  exact ⟨f.pulse,⟨a.1,Quint.high j,id,b.1⟩,⟨s,_,t⟩,b.2⟩

theorem cycle (h : Held x (load y) (Bell.packet i)) :
    run x 69556 (-8)=empty i ∧ Window (run x 69537) (empty i) ∧
    Sparse.Zone (run x 69537) (empty i) ∧
    Held (run x 524288) y (Bell.packet (advance i (run x 69108 168))) := by
  have r := read (y:=path (finish y)) h
  obtain ⟨p,w,t,s⟩ := route (y:=finish y) r
  rw [(layout _ _).2.1] at p w t
  have f := Fifo.returns s
  rw [←run_add] at p
  rw [←run_add,←run_add,(layout _ _).1] at f
  exact ⟨p,w,t,f⟩

end Rule30.Penta.Toll.East.StrikeGrid.Fifo.Drain
