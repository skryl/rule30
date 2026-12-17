import Rule30.PentaTollEastStrikeGridFifoWrite

/-! Keep a changing packet after the first alarm. A terminal zero
still drains before the first report. An empty slot emits and resets
to a terminal zero, so both the live and stopped regimes alternate.
All four unary selectors act on a real eastern sample. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Fifo.Cadence
open HiddenTile
open ForwardLoom.B75
open Routing.Op (Pins)
open Two.Feedback.Five (Held)
open Admission (Command)
set_option Elab.async false
set_option maxHeartbeats 2200000
set_option maxRecDepth 700

def advance (i : StrikePort.Digit) (b : Bool) := if i=2 then 0 else Fifo.advance i b

def back (a : Command) : List Strike.Cmd :=
  [(0,36),(0,21)] ++ List.replicate 15 (0,0) ++
    Memory.runOps (if a.1 then
      (if a.2 then [1,4,7,2,4,2,6,3] else [0,1,5,6,1,5,4,1])
      else (if a.2 then [0,1,4,2,3,6,0,1] else [0,0,2,6,1,0,0,1]))

def path (a : Command) (y : Row) :=
  Quint.primary (Strike.pack Drain.front (marker (Strike.pack (back a) y)))
def load (a : Command) (y : Row) := East.circuit false Drain.card.slot (path a (finish y))
def nextPacket (a : Command) (i : Quint.Label) : Quint.Label :=
  [if a.1 then 0 else 3,0,if a.2 then 0 else 3,2,1][i.val]!

theorem length (a : Command) : Strike.elapsed (back a)=311336 := by rcases a with ⟨u,v⟩;decide +revert +kernel

theorem phase (a : Command) (i : Quint.Label) :
    Strike.execute (back a) (Memory.start (Drain.secondPhase i))=finalPhase (nextPacket a i) :=
  by rcases a with ⟨u,v⟩;decide +revert +kernel

theorem layout (a : Command) (i : StrikePort.Digit) (b : Bool) :
    nextPacket a (Drain.digit i b)=Bell.packet (advance i (Admission.apply a b)) :=
  by rcases a with ⟨u,v⟩;decide +revert +kernel

variable {x y : Row} {j : Quint.Label} {i : StrikePort.Digit} {n : Nat}

theorem loadPins (a : Command) (h : Pins x n y) : Pins (load a x) (524288+n) (load a y) := by
  have r := East.supplyPins (direct:=false) Drain.card.slot (Quint.primaryPins
    (packPins Drain.front (markerPins (packPins (back a) (finishPins h)))))
  rw [Drain.lengths.1,length,show 69537+(14915+(98296+(14915+(311336+(15289+n)))))=524288+n
    by omega] at r
  exact r

theorem route (a : Command) (h : Held x (path a y) j) :
    run x 19 (-8)=Quint.high j ∧ Window x (Quint.high j) ∧ Sparse.Zone x (Quint.high j) ∧
    Holly.Held (run x 439462) y (finalPhase (nextPacket a j)) := by
  let z := Strike.pack (back a) y
  have f : Quint.Loaded x (target (Strike.pack Drain.front (marker z))) j := h
  have g : Memory.Launch x (Strike.pack Drain.front (marker z)) (Quint.phase j) :=
    ⟨by decide,f.launch⟩
  have v := Memory.train (cs:=Drain.front) (y:=marker z) g
  have s := Sparse.train (cs:=Drain.front) (y:=marker z) g
  rw [Drain.lengths.1,(Drain.phases j).1] at v s
  have w : Memory.Launch (run x 113211) (Strike.pack (back a) y) (Drain.secondPhase j) :=
    Memory.second (y:=z) v.2
  have b := Memory.train (cs:=back a) (y:=y) w
  have t := Sparse.train (cs:=back a) (y:=y) w
  rw [length,(Drain.phases j).2.1,phase,←run_add,←run_add] at b
  rw [length,←run_add] at t
  exact ⟨f.pulse,⟨v.1,Quint.high j,id,b.1⟩,⟨s,_,t⟩,b.2⟩

theorem cycle (a : Command) (h : Held x (load a y) (Bell.packet i)) :
    Write.Round x y (Bell.packet (advance i (Admission.apply a (run x 69108 168)))) (Drain.empty i) := by
  have r := Drain.read (i:=i) (y:=path a (finish y)) h
  obtain ⟨p,w,t,s⟩ := route a (y:=finish y) r
  rw [(Drain.layout _ _).2.1] at p w t
  have f := Fifo.returns s
  rw [←run_add] at p
  rw [←run_add,←run_add,layout] at f
  exact ⟨p,w,t,fun _ => ⟨Strike.pack (back a) (finish y),_,r⟩,f⟩

def controller : Controller Command := ⟨load,fun a {_ _ _} h => loadPins a h⟩

end Rule30.Penta.Toll.East.StrikeGrid.Fifo.Cadence
