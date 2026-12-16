import Rule30.PentaTollEastStrikeGridFifoDualControl

/-! Every binary state and fresh value may produce a stored low,
a stored high, or a stop. The five-input map handles all 81 tables.
The stopping operation has no alarm until the following slot. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Fifo.Relay
open HiddenTile
open ForwardLoom.B75
open Routing.Op (Pins)
open Two.Feedback.Five (Held)
open Block (Bit packet)
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 650

abbrev Rule := Bool → Bool → Bit
def apply (f : Rule) (q : Bit) (u v : Bool) : Bit := q.bind fun a => f a (if a then v else u)

def exit : Bit → Quint.Label
  | none => 2
  | some false => 0
  | some true => 1
def destination (f : Rule) (j : Quint.Label) : Quint.Label :=
  if j=0 then 3 else
  let a := Two.Feedback.Five.packet j
  exit (f (a.testBit 7) (a.testBit 3))

def header (j : Quint.Label) := (Dual.cover j).image (Dual.addr j)
def inverse (s : Quint.Label) : Quint.Label :=
  if s=header 0 then 0 else if s=header 1 then 1 else if s=header 2 then 2 else
    if s=header 3 then 3 else 4
def table (f : Rule) (s : Quint.Label) := destination f (inverse s)
def endTape (f : Rule) (y : Row) :=
  Splice.Signal.loadMap (table f) (Toll.Gate.tail (skew (skew (skew y))))
def slot (f : Rule) : Slot where
  load y := Two.Feedback.Control.Dense.load (Station.Mode.high.list false) (endTape f y)
  guard := by
    intro x y n h
    have t := Two.Feedback.Control.Dense.pins Toll.Gate.pad.safe (skewPins (skewPins (skewPins h)))
    rw [Toll.Gate.padCost] at t
    have e := Two.Feedback.Control.Dense.pins (Station.Mode.high.guarded false)
      (Toll.Gate.protectedMap (table f) t)
    rw [Station.Mode.count] at e
    rw [show 14912+n=19*9+(190+(19*760+(37+(37+(37+n))))) by omega]
    exact e

theorem launch (f : Rule) (j : Quint.Label) : Carries (slot f) j (destination f j) := by
  intro x y h
  have i : ∀a,(Dual.cover a).addr (Dual.addr a)=a := by decide +kernel
  have d : ∀a,Station.Mode.high.list false=(Dual.cover a).list ((Dual.cover a).pin (Dual.addr a)) :=
    by decide +kernel
  have e : ∀a,inverse (header a)=a := by decide +kernel
  have a : Held x (Two.Feedback.Control.Dense.load
      ((Dual.cover j).list ((Dual.cover j).pin (Dual.addr j))) (endTape f y))
      ((Dual.cover j).addr (Dual.addr j)) := by
    rw [i,←d]
    exact h
  have v := Station.Mode.header (m:=Dual.cover j) (p:=Dual.addr j) a
  have b := Splice.Signal.mapRun (f:=table f)
    (y:=Toll.Gate.tail (skew (skew (skew y)))) v.2.2
  have z : table f ((Dual.cover j).image (Dual.addr j))=destination f j := by
    change table f (header j)=_
    rw [table,e]
  rw [z,Toll.frame] at b
  have q := triple (Toll.Gate.waitFor b)
  rw [more,more,Toll.frame,more] at q
  exact q

def back : List Strike.Cmd :=
  [(0,36),(0,21)] ++ List.replicate 15 (0,0) ++ Memory.runOps [3,5,6,2,4,7,6,1]

def path (y : Row) := Plate.strip (Strike.pack back y)
def reduce (f : Rule) (y : Row) := East.circuit false (slot f) (path (finish y))
def landing (j : Quint.Label) : Quint.Label := [0,0,0,3,4][j.val]!

theorem length : Strike.elapsed back=311336 := by decide +kernel

theorem phase (j : Quint.Label) :
    Strike.execute back (Memory.start (Drain.secondPhase j))=finalPhase (landing j) :=
  by decide +revert +kernel

theorem projected (f : Rule) (a b : Bool) :
    destination f (packet (some a) (some b))=exit (f a b) := by
  cases a <;> cases b <;> rfl

theorem exits (v : Bit) (z : Bool) :
    landing (East.output false (exit v) z)=packet none v ∧
      Quint.high (East.output false (exit v) z)=false := by
  rcases v with _|(_|_) <;> cases z <;> exact ⟨rfl,rfl⟩

theorem layout (f : Rule) (a : Bit) (u v z : Bool) :
    let b := East.output false (destination f (packet a (Dual.second a u v))) z
    landing b=packet none (apply f a u v) ∧ Quint.high b=a.isNone := by
  dsimp only
  rcases a with _|a
  · exact ⟨rfl,rfl⟩
  change landing (East.output false (destination f (packet (some a) (some (if a then v else u)))) z)=_ ∧
    Quint.high (East.output false (destination f (packet (some a) (some (if a then v else u)))) z)=_
  rw [projected]
  exact exits _ _

variable {x y : Row} {n : Nat} {j : Quint.Label}

theorem reducePins (f : Rule) (h : Pins x n y) : Pins (reduce f x) (524288+n) (reduce f y) := by
  have r := East.supplyPins (direct:=false) (slot f) (Quint.primaryPins
    (packPins Drain.front (markerPins (packPins back (finishPins h)))))
  rw [Drain.lengths.1,length,show 69537+(14915+(98296+(14915+(311336+(15289+n)))))=524288+n
    by omega] at r
  exact r

theorem route (h : Held x (path y) j) :
    run x 19 (-8)=Quint.high j ∧ Window x (Quint.high j) ∧ Sparse.Zone x (Quint.high j) ∧
    Holly.Held (run x 439462) y (finalPhase (landing j)) := by
  let z := Strike.pack back y
  have f : Quint.Loaded x (target (Strike.pack Drain.front (marker z))) j := h
  have a : Memory.Launch x (Strike.pack Drain.front (marker z)) (Quint.phase j) :=
    ⟨by decide,f.launch⟩
  have v := Memory.train (cs:=Drain.front) (y:=marker z) a
  have s := Sparse.train (cs:=Drain.front) (y:=marker z) a
  rw [Drain.lengths.1,(Drain.phases j).1] at v s
  have w : Memory.Launch (run x 113211) (Strike.pack back y) (Drain.secondPhase j) :=
    Memory.second (y:=z) v.2
  have b := Memory.train (cs:=back) (y:=y) w
  have t := Sparse.train (cs:=back) (y:=y) w
  rw [length,(Drain.phases j).2.1,phase,←run_add,←run_add] at b
  rw [length,←run_add] at t
  exact ⟨f.pulse,⟨v.1,Quint.high j,id,b.1⟩,⟨s,_,t⟩,b.2⟩

theorem cycle (f : Rule) (a : Bit) (u v : Bool)
    (h : Held x (reduce f y) (packet a (Dual.second a u v))) :
    Write.Round x y (packet none (apply f a u v)) a.isNone := by
  have r := East.round (direct:=false) (y:=path (finish y)) (launch f _) h
  obtain ⟨p,w,t,s⟩ := route (y:=finish y) r
  have q := Fifo.returns s
  rw [(layout _ _ _ _ _).2] at p w t
  rw [←run_add] at p
  rw [←run_add,←run_add,(layout _ _ _ _ _).1] at q
  exact ⟨p,w,t,fun _ => ⟨Strike.pack back (finish y),_,r⟩,q⟩

end Rule30.Penta.Toll.East.StrikeGrid.Fifo.Relay
