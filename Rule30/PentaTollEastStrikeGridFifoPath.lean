import Rule30.PentaTollEastStrikeGridMemory

/-! A stationary four-packet FIFO. The same western command is repeated
on every turn. The pair 11 loses its head. The resulting singleton one
is read on the next turn and writes either 11 or a singleton zero.
A zero is removed without an append. The empty queue stays empty. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Fifo
open HiddenTile
open ForwardLoom.B75
open Meter (spins spinCost spinApply)
open Routing.Op (Pins)
open Two.Feedback.Five (Held)
set_option Elab.async false
set_option maxHeartbeats 20000000
set_option maxRecDepth 650

def contents (i : StrikePort.Digit) : List Bool := [[false],[true],[],[true,true]][i.val]!
def step (w : List Bool) (b : Bool) : List Bool :=
  w.tail ++ if w=[true] then (if b then [false] else [true,true]) else []
def label (i : StrikePort.Digit) (b : Bool) : StrikePort.Digit :=
  if i=1 then (if b then 2 else 0) else if i=3 then 1 else 3
def targetPacket (j : StrikePort.Digit) : StrikePort.Digit := [3,1,0,2][j.val]!
def advance (i : StrikePort.Digit) (b : Bool) := targetPacket (label i b)
def beat (i : StrikePort.Digit) := decide (i=3)

theorem action (i : StrikePort.Digit) (b : Bool) :
    contents (advance i b)=step (contents i) b ∧
    Memory.matchesPacket 1 (label i b)=beat i :=
  by decide +revert +kernel

theorem observe (i : StrikePort.Digit) :
    (StrikePort.code i).testBit 5=(contents i).headD false ∧
    ((StrikePort.code i).testBit 5 && (StrikePort.code i).testBit 4)=beat i ∧
    ((StrikePort.code i).testBit 5=false ∧ (StrikePort.code i).testBit 4=true ↔ contents i=[]) :=
  by decide +revert +kernel

/-- Both logical bits survive the return. These phases land at
all five Toll packets in order. -/
def finalPhase (i : Two.Feedback.Five.State) : Holly.Phase := [4,2,5,3,6][i.val]!
def destination (closed : Bool) (i : StrikePort.Digit) : Two.Feedback.Five.State :=
  if closed then [1,4,1,0][i.val]! else StrikePort.state (targetPacket i)

def tailOps (closed : Bool) : List Strike.Cmd :=
  [(0,36),(0,21)] ++ List.replicate 15 (0,0) ++
    Memory.runOps (if closed then [0,0,0,3,5,5,7,5] else [0,0,0,0,2,1,3,7])

theorem arrival (i : Two.Feedback.Five.State) :
    Meter.rotated 5 (Holly.Home.Nine.landedPhase false (finalPhase i))=
      Holly.entry (Toll.landing i) :=
  by decide +revert +kernel

theorem exitPhase (c : Bool) (i : StrikePort.Digit) :
    Strike.execute (tailOps c)
      (Memory.start (Meter.rotated 7 (Memory.middle (Memory.swap 1 i))))=
      finalPhase (destination c i) :=
  by decide +revert +kernel

theorem lengths (c : Bool) :
    Strike.elapsed (Memory.early 1)=98296 ∧ Strike.elapsed (tailOps c)=311336 :=
  ⟨(Memory.lengths 1 0).1,by cases c <;> decide +kernel⟩

def path (c : Bool) (y : Row) := Filter.primary (Memory.lead 1)
  (Strike.pack (Memory.early 1) (marker (Strike.pack (tailOps c) y)))

def pairBits (i : StrikePort.Digit) := (i.val.testBit 0,i.val.testBit 1)
def card : Station.Card :=
  ⟨.report,fun p => if p.1 then (if p.2 then 3 else 2) else 0,false⟩
def launchPacket (i : StrikePort.Digit) := card.dest (pairBits i)
def load (y : Row) := East.circuit false card.slot (path false (finish y))

variable {x y : Row} {i : StrikePort.Digit} {n : Nat}

theorem pathPins (c : Bool) (h : Pins x n y) : Pins (path c x) (439462+n) (path c y) := by
  have r := Filter.primaryPins (Memory.lead 1)
    (packPins (Memory.early 1) (markerPins (packPins (tailOps c) h)))
  rw [(lengths c).1,(lengths c).2,show 14915+(98296+(14915+(311336+n)))=439462+n by omega] at r
  exact r

theorem loadPins (h : Pins x n y) : Pins (load x) (524288+n) (load y) := by
  rw [show 524288+n=69537+(439462+(15289+n)) by omega]
  exact East.supplyPins (direct:=false) card.slot (pathPins false (finishPins h))

theorem launch (i : StrikePort.Digit) : Carries card.slot (StrikePort.state i) (launchPacket i) := by
  have d : ∀j,card.mode.addr (pairBits j)=StrikePort.state j := by decide +kernel
  rw [←d]
  intro x y h
  exact Station.Card.ordinary (c:=card) (p:=pairBits i) rfl h

theorem read (h : Held x (East.circuit false card.slot y) (StrikePort.state i)) :
    Held (run x 69537) y (StrikePort.state (label i (run x 69108 168))) := by
  by_cases l : i=1
  · subst i
    have c : Carries card.slot (StrikePort.state 1) 2 := launch 1
    obtain ⟨_,_,b,r⟩ := East.reading (direct:=false) (y:=y) c h
    have e : ∀v,East.emit false v=StrikePort.state (label 1 v) := by decide +kernel
    rw [←b,e] at r
    exact r
  have r := East.round (direct:=false) (y:=y) (launch i) h
  have e : ∀j, j≠1 → ∀u v,East.output false (launchPacket j) u=StrikePort.state (label j v) :=
    by decide +kernel
  rw [e i l _ (run x 69108 168)] at r
  exact r

theorem route (c : Bool) (h : Held x (path c y) (StrikePort.state i)) :
    run x 19 (-8)=Memory.matchesPacket 1 i ∧ Window x (Memory.matchesPacket 1 i) ∧
    run x 1464 (-881)=(!Memory.matchesPacket 1 i) ∧
    Holly.Held (run x 439462) y (finalPhase (destination c i)) := by
  let z := Strike.pack (tailOps c) y
  have f : Filter.Loaded x (target (Strike.pack (Memory.early 1) (marker z))) (Memory.lead 1) i := h
  have g : Memory.Launch x (Strike.pack (Memory.early 1) (marker z))
      (Filter.phase (Memory.lead 1) i) := ⟨by decide,f.launch⟩
  obtain ⟨p,u,v⟩ := Memory.entered 1 i
  have bit := g.sound (by decide) (by decide) (by decide) (fun _ => rfl) 486 (by decide)
  have pick : ∀j, (if (7:Nat)=7 ∧ Filter.phase (Memory.lead 1) j=0 ∧ (486:Nat)=486 then false
      else Strike.carrier 72 7 486)=(!Memory.matchesPacket 1 j) := by decide +kernel
  rw [←run_add,pick] at bit
  have a := Memory.train (cs:=Memory.early 1) (y:=marker z) g
  rw [(lengths c).1,Memory.align,u] at a
  have b := Memory.train (cs:=tailOps c) (y:=y) (Memory.second (y:=z) a.2)
  rw [(lengths c).2,exitPhase,←run_add,←run_add] at b
  refine ⟨f.pulse.trans p,⟨a.1,decide (Meter.rotated 7 (Memory.middle (Memory.swap 1 i))=0),
    ?_,?_⟩,bit,b.2⟩
  · exact fun t => decide_eq_true (v t)
  simpa only [decide_eq_true_eq] using b.1

theorem returns {j : Two.Feedback.Five.State} (h : Holly.Held x (finish y) (finalPhase j)) :
    Held (run x 15289) y j := by
  have v : Holly.Home.Nine.Flight false x 1274 (finalPhase j)
      (Holly.load (spins 5) (Toll.entry (skewed 7 y))) := ⟨by decide,h⟩
  have r := Holly.Held.step (a:=spins 5) (y:=Toll.entry (skewed 7 y)) v.read
  rw [spinCost,spinApply,arrival,Toll.frame,
    show (Holly.Home.Nine.landing false).length=5 by rfl] at r
  have p := restored (n:=7) (y:=y) (ingress (a:=j) (y:=skewed 7 y) r)
  rw [←drift,more,more,more] at p
  rw [show (↑(1274:Nat):Int)-971-6*↑(5:Nat)+(-6*↑(5:Nat)+(-12+ -33*↑(7:Nat)))=0 by omega,
    origin,show 1847+10*1274+13*5+(13*5+(26+78*7))=15289 by decide] at p
  exact p

theorem cycle (h : Held x (load y) (StrikePort.state i)) :
    run x 69556 (-8)=beat i ∧ Window (run x 69537) (beat i) ∧
    run x 71001 (-881)=(!beat i) ∧
    Held (run x 524288) y (StrikePort.state (advance i (run x 69108 168))) := by
  have r := read (y:=path false (finish y)) h
  obtain ⟨p,w,c,s⟩ := route false (y:=finish y) r
  rw [(action _ _).2] at p w c
  have f := returns s
  rw [←run_add] at p c
  rw [←run_add,←run_add] at f
  exact ⟨p,w,c,f⟩

end Rule30.Penta.Toll.East.StrikeGrid.Fifo
