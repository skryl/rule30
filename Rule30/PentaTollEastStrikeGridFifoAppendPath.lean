import Rule30.PentaTollEastStrikeGridFifoStem

/-! A physical append while a finite input is still being read.
Preliminary slots use the head and the flag at sites 7 and 2 to
remember a generated pair of ones. At the end of the input the pair
becomes the live queue. Without a pair the queue becomes empty. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Fifo.Append
open HiddenTile
open ForwardLoom.B75
open Routing.Op (Pins)
open Two.Feedback.Five (Held)
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 650

def card : Station.Card :=
  ⟨.high,fun p => if p.1 || !p.2 then 1 else 0,false⟩

def back : List Strike.Cmd :=
  [(0,36),(0,21)] ++ List.replicate 15 (0,0) ++ Memory.runOps [0,0,0,0,0,0,6,4]

def last (y : Row) :=
  Quint.primary (Strike.pack Drain.front (marker (Strike.pack back y)))
def path : Option Bool → Row → Row
  | some a => Stem.path (some a)
  | none => last
def pass (c : Option Bool) (y : Row) := East.circuit false card.slot (path c (finish y))

def following (c : Option Bool) (q : Bool) : Quint.Label :=
  match c with
  | some a => Stem.packet a q
  | none => Closed.packet (Closed.held q 1)

theorem length : Strike.elapsed back=311336 := by decide +kernel

theorem phase (q : Bool) :
    Strike.execute back (Memory.start (Drain.secondPhase (Stem.label q)))=
      finalPhase (following none q) := by decide +revert +kernel

theorem launch (a q : Bool) :
    Carries card.slot (Stem.packet a q) (card.dest (a,!q)) := by
  intro x y h
  exact Station.Card.ordinary (c:=card) (p:=(a,!q)) rfl h

theorem layout (a q r : Bool) :
    East.output false (card.dest (a,!q)) r=Stem.label (q || a) :=
  by decide +revert +kernel

variable {x y : Row} {q : Bool} {n : Nat}

theorem lastPins (h : Pins x n y) : Pins (last x) (439462+n) (last y) := by
  have r := Quint.primaryPins (packPins Drain.front (markerPins (packPins back h)))
  rw [Drain.lengths.1,length,show 14915+(98296+(14915+(311336+n)))=439462+n by omega] at r
  exact r

theorem pathPins (c : Option Bool) (h : Pins x n y) : Pins (path c x) (439462+n) (path c y) := by
  cases c with
  | none => exact lastPins h
  | some a =>
    have r := Quint.primaryPins (packPins Drain.front (markerPins (packPins (Stem.back (some a)) h)))
    rw [Drain.lengths.1,Stem.length,show 14915+(98296+(14915+(311336+n)))=439462+n by omega] at r
    exact r

theorem passPins (c : Option Bool) (h : Pins x n y) : Pins (pass c x) (524288+n) (pass c y) := by
  rw [show 524288+n=69537+(439462+(15289+n)) by omega]
  exact East.supplyPins (direct:=false) card.slot (pathPins c (finishPins h))

theorem route (c : Option Bool) (h : Held x (path c y) (Stem.label q)) :
    run x 19 (-8)=false ∧ Window x false ∧ Sparse.Zone x false ∧
    Holly.Held (run x 439462) y (finalPhase (following c q)) := by
  cases c with
  | some a => exact Stem.route (some a) (b:=q) (y:=y) h
  | none =>
    let z := Strike.pack back y
    have f : Quint.Loaded x (target (Strike.pack Drain.front (marker z))) (Stem.label q) := h
    have g : Memory.Launch x (Strike.pack Drain.front (marker z)) (Quint.phase (Stem.label q)) :=
      ⟨by decide,f.launch⟩
    have v := Memory.train (cs:=Drain.front) (y:=marker z) g
    have s := Sparse.train (cs:=Drain.front) (y:=marker z) g
    have d := (Stem.layout false q false).2.1
    rw [Drain.lengths.1,(Drain.phases (Stem.label q)).1,d] at v s
    have w : Memory.Launch (run x 113211) (Strike.pack back y) (Drain.secondPhase (Stem.label q)) :=
      Memory.second (y:=z) v.2
    have e := Memory.train (cs:=back) (y:=y) w
    have t := Sparse.train (cs:=back) (y:=y) w
    rw [length,(Drain.phases (Stem.label q)).2.1,d,phase,←run_add,←run_add] at e
    rw [length,←run_add] at t
    exact ⟨f.pulse.trans d,⟨v.1,false,id,e.1⟩,⟨s,_,t⟩,e.2⟩

def saved (x : Row) := if run x 69537 3 then x 7 else x 2

theorem preliminary (c : Option Bool) (a q : Bool) (h : Held x (pass c y) (Stem.packet a q)) :
    Stem.Cycle x y (following c (q || a)) false ∧ saved x=q := by
  have r := East.round (direct:=false) (y:=path c (finish y)) (launch a q) h
  rw [layout] at r
  obtain ⟨p,w,t,s⟩ := route c (q:=q || a) (y:=finish y) r
  have f := Fifo.returns s
  rw [←run_add] at p
  rw [←run_add,←run_add] at f
  have d : run x 69537 3=false :=
    (Stem.sample r 3 (by decide)).trans (Stem.layout a (q || a) false).2.2
  refine ⟨⟨p,by simp [Stem.vacant,d],w,t,f⟩,?_⟩
  rw [saved,d,if_neg (by decide)]
  exact (Stem.sample h 2 (by decide)).trans (Stem.observe a q).2

theorem lastSaved (i : StrikePort.Digit) (b : Bool) :
    let w := Two.Feedback.Five.packet (Closed.packet i)
    let v := Two.Feedback.Five.packet (Drain.digit i b)
    (if v.testBit 3 then w.testBit 7 else w.testBit 2)=(contents i).headD false :=
  by decide +revert +kernel

theorem terminal (i : StrikePort.Digit) (h : Held x (Reference.load y) (Closed.packet i)) :
    Stem.Cycle x y (Closed.packet (advance i false)) (Drain.empty i) ∧
    saved x=(contents i).headD false := by
  refine ⟨Stem.terminal i h,?_⟩
  have r := East.round (direct:=false) (y:=Reference.path (finish y)) (Reference.launch i) h
  rw [(Reference.layout i (East.pin x)).1,Holly.Home.period] at r
  rw [saved,show (2:Int)=↑(2:Nat) by rfl,Stem.sample h _ (by decide),
    show (7:Int)=↑(7:Nat) by rfl,Stem.sample h _ (by decide),
    show (3:Int)=↑(3:Nat) by rfl,Stem.sample r _ (by decide)]
  exact lastSaved _ _

end Rule30.Penta.Toll.East.StrikeGrid.Fifo.Append
