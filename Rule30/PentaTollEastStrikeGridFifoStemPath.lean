import Rule30.PentaTollEastStrikeGridFifoControl

/-! An arbitrary finite queue before the recurring singleton rule.
Each preliminary slot carries a literal head and the final symbol in
a single packet. The next head comes from the western instruction.
The four incoming packets never trigger a report during these slots. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Fifo.Stem
open HiddenTile
open ForwardLoom.B75
open Routing.Op (Pins)
open Two.Feedback.Five (Held)
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 650

/-- In a preliminary packet, site 7 is the head and site 2 the last symbol. -/
def packet (a b : Bool) := Station.Mode.high.addr (a,!b)
def label (b : Bool) : Quint.Label := if b then 4 else 3
def following (c : Option Bool) (b : Bool) : Quint.Label :=
  match c with
  | some a => packet a b
  | none => Closed.packet (Closed.initial b)

theorem observe (a b : Bool) :
    let w := Two.Feedback.Five.packet (packet a b)
    w.testBit 7=a ∧ w.testBit 2=b :=
  by decide +revert +kernel

def card : Station.Card := ⟨.high,fun p => if p.2 then 0 else 1,false⟩
def back (c : Option Bool) : List Strike.Cmd :=
  ([(0,36),(0,21)] : List Strike.Cmd) ++ List.replicate 15 ((0,0) : Strike.Cmd) ++
    Memory.runOps (match c with
      | some false => [0,0,0,0,0,1,2,4]
      | some true => [0,0,0,0,0,0,2,6]
      | none => [0,0,0,0,0,1,3,3])

def path (c : Option Bool) (y : Row) :=
  Quint.primary (Strike.pack Drain.front (marker (Strike.pack (back c) y)))
def pass (c : Option Bool) (y : Row) := East.circuit false card.slot (path c (finish y))

theorem length (c : Option Bool) : Strike.elapsed (back c)=311336 := by
  cases c with
  | none => decide +kernel
  | some a => decide +revert +kernel

theorem phase (c : Option Bool) (b : Bool) :
    Strike.execute (back c) (Memory.start (Drain.secondPhase (label b)))=
      finalPhase (following c b) := by
  cases c with
  | none => decide +revert +kernel
  | some a => decide +revert +kernel

theorem launch (a b : Bool) :
    Carries card.slot (packet a b) (card.dest (a,!b)) := by
  intro x y h
  exact Station.Card.ordinary (c:=card) (p:=(a,!b)) rfl h

theorem layout (a b r : Bool) :
    East.output false (card.dest (a,!b)) r=label b ∧
    Quint.high (label b)=false ∧
    (Two.Feedback.Five.packet (label b)).testBit 3=false :=
  by decide +revert +kernel

variable {x y : Row} {b : Bool} {n : Nat} {j : Quint.Label}

theorem passPins (c : Option Bool) (h : Pins x n y) : Pins (pass c x) (524288+n) (pass c y) := by
  have r := East.supplyPins (direct:=false) card.slot (Quint.primaryPins
    (packPins Drain.front (markerPins (packPins (back c) (finishPins h)))))
  rw [Drain.lengths.1,length,show 69537+(14915+(98296+(14915+(311336+(15289+n)))))=524288+n
    by omega] at r
  exact r

theorem route (c : Option Bool) (h : Held x (path c y) (label b)) :
    run x 19 (-8)=false ∧ Window x false ∧ Sparse.Zone x false ∧
    Holly.Held (run x 439462) y (finalPhase (following c b)) := by
  let z := Strike.pack (back c) y
  have f : Quint.Loaded x (target (Strike.pack Drain.front (marker z))) (label b) := h
  have g : Memory.Launch x (Strike.pack Drain.front (marker z)) (Quint.phase (label b)) :=
    ⟨by decide,f.launch⟩
  have v := Memory.train (cs:=Drain.front) (y:=marker z) g
  have s := Sparse.train (cs:=Drain.front) (y:=marker z) g
  have d := (layout false b false).2.1
  rw [Drain.lengths.1,(Drain.phases (label b)).1,d] at v s
  have w : Memory.Launch (run x 113211) (Strike.pack (back c) y) (Drain.secondPhase (label b)) :=
    Memory.second (y:=z) v.2
  have e := Memory.train (cs:=back c) (y:=y) w
  have t := Sparse.train (cs:=back c) (y:=y) w
  rw [length,(Drain.phases (label b)).2.1,d,phase,←run_add,←run_add] at e
  rw [length,←run_add] at t
  exact ⟨f.pulse.trans d,⟨v.1,false,id,e.1⟩,⟨s,_,t⟩,e.2⟩

def vacant (x : Row) := x 2 && !x 7 && run x 69537 3

structure Cycle (x y : Row) (s : Quint.Label) (q : Bool) : Prop where
  contact : run x 69556 (-8)=q
  register : vacant x=q
  window : Window (run x 69537) q
  sparse : Sparse.Zone (run x 69537) q
  next : Held (run x 524288) y s

theorem sample (h : Held x y j) (i : Nat) (l : i<8) :
    x i=(Two.Feedback.Five.packet j).testBit i := by
  simpa only [Int.zero_add] using (h.data i l).symm

theorem preliminary (c : Option Bool) (a b : Bool) (h : Held x (pass c y) (packet a b)) :
    Cycle x y (following c b) false := by
  have r := East.round (direct:=false) (y:=path c (finish y)) (launch a b) h
  rw [(layout a b (East.pin x)).1] at r
  obtain ⟨p,w,t,s⟩ := route c (b:=b) (y:=finish y) r
  have f := Fifo.returns s
  rw [←run_add] at p
  rw [←run_add,←run_add] at f
  refine ⟨p,?_,w,t,f⟩
  have d : run x 69537 3=false := (sample r 3 (by decide)).trans (layout a b false).2.2
  simp [vacant,d]

theorem lastLayout (i : StrikePort.Digit) (b : Bool) :
    let w := Two.Feedback.Five.packet (Closed.packet i)
    let v := Two.Feedback.Five.packet (Drain.digit i b)
    (w.testBit 2 && !w.testBit 7 && v.testBit 3)=Drain.empty i :=
  by decide +revert +kernel

theorem terminal (i : StrikePort.Digit) (h : Held x (Reference.load y) (Closed.packet i)) :
    Cycle x y (Closed.packet (advance i false)) (Drain.empty i) := by
  obtain ⟨p,w,t,f⟩ := Reference.cycle (i:=i) (y:=y) h
  have r := East.round (direct:=false) (y:=Reference.path (finish y)) (Reference.launch i) h
  rw [(Reference.layout i (East.pin x)).1,Holly.Home.period] at r
  refine ⟨p,?_,w,t,f⟩
  rw [vacant,show (2:Int)=↑(2:Nat) by rfl,sample h _ (by decide),
    show (7:Int)=↑(7:Nat) by rfl,sample h _ (by decide),
    show (3:Int)=↑(3:Nat) by rfl,sample r _ (by decide)]
  exact lastLayout _ _

end Rule30.Penta.Toll.East.StrikeGrid.Fifo.Stem
