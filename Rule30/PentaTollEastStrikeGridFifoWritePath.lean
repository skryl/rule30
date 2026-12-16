import Rule30.PentaTollEastStrikeGridFifoPlate

/-! A generated pair can write a new symbol. A visit consumes
both cells of 11 and stores a fresh binary value in a singleton.
The next command may restore the pair even after writing a zero,
or drain the zero. An empty queue always stays empty. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Fifo.Write
open HiddenTile
open ForwardLoom.B75
open Routing.Op (Pins)
open Two.Feedback.Five (Held)
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 650

abbrev Op := Bool × Admission.Command
def value (a : Op) (b : Bool) := Admission.apply a.2 b
def advance (a : Op) (i : StrikePort.Digit) (b : Bool) : StrikePort.Digit :=
  if i=3 then Closed.initial (value a b)
  else if i=1 ∨ (i=0 ∧ a.1=true) then 3 else 2

def action (a : Op) (w : List Bool) (b : Bool) : List Bool :=
  if w=[true,true] then [value a b]
  else if w=[true] ∨ (w=[false] ∧ a.1=true) then [true,true] else []

theorem law (a : Op) (i : StrikePort.Digit) (b : Bool) :
    contents (advance a i b)=action a (contents i) b := by
  rcases a with ⟨r,l,h⟩
  decide +revert +kernel

def card : Station.Card :=
  ⟨.high,fun p => if p.1 then (if p.2 then 0 else 2) else (if p.2 then 1 else 3),false⟩

def ops (a : Op) : List (Fin 8) :=
  match a with
  | (false,false,false) => [0,6,0,3,7,6,2,1]
  | (false,false,true) => [0,1,3,0,7,2,1,1]
  | (false,true,false) => [0,0,7,1,4,7,4,3]
  | (false,true,true) => [0,6,0,3,7,5,6,6]
  | (true,false,false) => [1,6,0,6,7,1,6,2]
  | (true,false,true) => [0,1,5,4,1,7,5,4]
  | (true,true,false) => [0,0,5,7,6,1,4,0]
  | (true,true,true) => [1,6,0,6,7,5,5,5]

def back (a : Op) : List Strike.Cmd :=
  [(0,36),(0,21)] ++ List.replicate 15 (0,0) ++ Memory.runOps (ops a)

def path (a : Op) (y : Row) := Plate.strip (Strike.pack (back a) y)
def load (a : Op) (y : Row) := East.circuit false card.slot (path a (finish y))

def digit (i : StrikePort.Digit) (b : Bool) : Quint.Label :=
  if i=3 then (if b then 2 else 0) else if i=2 then 1 else if i=1 then 3 else 4

def nextPacket (a : Op) (j : Quint.Label) : Quint.Label :=
  [if a.2.1 then 4 else 3,0,if a.2.2 then 4 else 3,1,if a.1 then 1 else 0][j.val]!

theorem length (a : Op) : Strike.elapsed (back a)=311336 := by
  rcases a with ⟨r,l,h⟩
  decide +revert +kernel

theorem phase (a : Op) (j : Quint.Label) :
    Strike.execute (back a) (Memory.start (Drain.secondPhase j))=
      finalPhase (nextPacket a j) := by
  rcases a with ⟨r,l,h⟩
  decide +revert +kernel

theorem layout (a : Op) (i : StrikePort.Digit) (b : Bool) :
    nextPacket a (digit i b)=Closed.packet (advance a i b) ∧
    Quint.high (digit i b)=Drain.empty i := by
  rcases a with ⟨r,l,h⟩
  decide +revert +kernel

theorem launch (i : StrikePort.Digit) :
    Carries card.slot (Closed.packet i) (card.dest (Closed.args i)) := by
  have d : ∀j,card.mode.addr (Closed.args j)=Closed.packet j := by decide +kernel
  rw [←d]
  intro x y h
  exact Station.Card.ordinary (c:=card) (p:=Closed.args i) rfl h

variable {x y : Row} {i : StrikePort.Digit} {j : Quint.Label} {n : Nat}

theorem loadPins (a : Op) (h : Pins x n y) : Pins (load a x) (524288+n) (load a y) := by
  have r := East.supplyPins (direct:=false) card.slot (Quint.primaryPins
    (packPins Drain.front (markerPins (packPins (back a) (finishPins h)))))
  rw [Drain.lengths.1,length,show 69537+(14915+(98296+(14915+(311336+(15289+n)))))=524288+n
    by omega] at r
  exact r

theorem receive (h : Held x (East.circuit false card.slot y) (Closed.packet i)) :
    Held (run x 69537) y (digit i (run x 69108 168)) := by
  by_cases l : i=3
  · subst i
    have c : Carries card.slot (Closed.packet 3) 2 := launch 3
    obtain ⟨_,_,b,r⟩ := East.reading (direct:=false) (y:=y) c h
    have e : ∀v,East.emit false v=digit 3 v := by decide +kernel
    rw [←b,e] at r
    exact r
  have r := East.round (direct:=false) (y:=y) (launch i) h
  have e : ∀k, k≠3 → ∀u v,East.output false (card.dest (Closed.args k)) u=digit k v :=
    by decide +kernel
  rw [e i l _ (run x 69108 168)] at r
  exact r

theorem route (a : Op) (h : Held x (path a y) j) :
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

theorem cycle (a : Op) (h : Held x (load a y) (Closed.packet i)) :
    run x 69556 (-8)=Drain.empty i ∧ Window (run x 69537) (Drain.empty i) ∧
    Sparse.Zone (run x 69537) (Drain.empty i) ∧ Plate.Ready (run x 69537) ∧
    Held (run x 524288) y (Closed.packet (advance a i (run x 69108 168))) := by
  have r := receive (i:=i) (y:=path a (finish y)) h
  obtain ⟨p,w,t,s⟩ := route a (y:=finish y) r
  rw [(layout a _ _).2] at p w t
  have f := Fifo.returns s
  rw [←run_add] at p
  rw [←run_add,←run_add,(layout a _ _).1] at f
  exact ⟨p,w,t,⟨Strike.pack (back a) (finish y),_,r⟩,f⟩

end Rule30.Penta.Toll.East.StrikeGrid.Fifo.Write
