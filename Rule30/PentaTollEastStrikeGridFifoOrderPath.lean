import Rule30.PentaTollEastStrikeGridFifoOrderLaw

/-! A generated one can be gated by the saved bit in the physical packet.
An unconditional zero, an unconditional one and a gated one occupy the
same slot duration. The update can hold, clear or OR in the actual head. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Fifo.Order
open HiddenTile
open ForwardLoom.B75
open Routing.Op (Pins)
open Two.Feedback.Five (Held)
set_option Elab.async false
set_option maxHeartbeats 1700000
set_option maxRecDepth 680

inductive Mode where
  | hold | save | clear
  deriving DecidableEq

def update : Mode → Bool → Bool → Bool
  | .hold,q,_ => q
  | .save,q,b => q || b
  | .clear,_,_ => false

inductive Face where
  | literal (b : Bool)
  | optional (b : Bool)
  | quiet
  deriving DecidableEq

def Face.valid : Face → Bool → Bool
  | .literal _,_ => true
  | .optional _,q => q
  | .quiet,_ => false

def Face.value : Face → Bool → Bool
  | .literal a,_ => a
  | .optional a,q => q && a
  | .quiet,_ => false

abbrev Port := Option Face

def following : Port → Bool → Quint.Label
  | none,q => Append.following none q
  | some c,q => Stem.packet (c.value q) q

def card (m : Mode) : Station.Card :=
  ⟨.high,fun p => if update m (!p.2) p.1 then 1 else 0,false⟩

def ops : Port → List (Fin 8)
  | none => [0,0,0,0,0,0,6,4]
  | some (.literal true) => [0,0,0,0,0,0,2,6]
  | some (.optional true) => [0,0,0,0,0,1,1,1]
  | _ => [0,0,0,0,0,1,2,4]

def back (c : Port) : List Strike.Cmd :=
  [(0,36),(0,21)] ++ List.replicate 15 (0,0) ++ Memory.runOps (ops c)

def path (c : Port) (y : Row) :=
  Quint.primary (Strike.pack Drain.front (marker (Strike.pack (back c) y)))
def pass (m : Mode) (c : Port) (y : Row) := East.circuit false (card m).slot (path c (finish y))

theorem length (c : Port) : Strike.elapsed (back c)=311336 := by
  rcases c with _|((_ | _) | (_ | _) | _) <;> decide +kernel

theorem phase (c : Port) (q : Bool) :
    Strike.execute (back c) (Memory.start (Drain.secondPhase (Stem.label q)))=
      finalPhase (following c q) := by
  cases c with
  | none => decide +revert +kernel
  | some f =>
    cases f with
    | literal a => decide +revert +kernel
    | optional a => decide +revert +kernel
    | quiet => decide +revert +kernel

theorem launch (m : Mode) (a q : Bool) :
    Carries (card m).slot (Stem.packet a q) ((card m).dest (a,!q)) := by
  intro x y h
  exact Station.Card.ordinary (c:=card m) (p:=(a,!q)) rfl h

theorem layout (m : Mode) (a q r : Bool) :
    East.output false ((card m).dest (a,!q)) r=Stem.label (update m q a) := by
  cases m <;> decide +revert +kernel

variable {x y : Row} {q : Bool} {n : Nat}

theorem passPins (m : Mode) (c : Port) (h : Pins x n y) :
    Pins (pass m c x) (524288+n) (pass m c y) := by
  have r := East.supplyPins (direct:=false) (card m).slot (Quint.primaryPins
    (packPins Drain.front (markerPins (packPins (back c) (finishPins h)))))
  rw [Drain.lengths.1,length,show 69537+(14915+(98296+(14915+(311336+(15289+n)))))=524288+n
    by omega] at r
  exact r

theorem route (c : Port) (h : Held x (path c y) (Stem.label q)) :
    run x 19 (-8)=false ∧ Window x false ∧ Sparse.Zone x false ∧
    Holly.Held (run x 439462) y (finalPhase (following c q)) := by
  let z := Strike.pack (back c) y
  have f : Quint.Loaded x (target (Strike.pack Drain.front (marker z))) (Stem.label q) := h
  have g : Memory.Launch x (Strike.pack Drain.front (marker z)) (Quint.phase (Stem.label q)) :=
    ⟨by decide,f.launch⟩
  have v := Memory.train (cs:=Drain.front) (y:=marker z) g
  have s := Sparse.train (cs:=Drain.front) (y:=marker z) g
  have d := (Stem.layout false q false).2.1
  rw [Drain.lengths.1,(Drain.phases (Stem.label q)).1,d] at v s
  have w : Memory.Launch (run x 113211) (Strike.pack (back c) y) (Drain.secondPhase (Stem.label q)) :=
    Memory.second (y:=z) v.2
  have e := Memory.train (cs:=back c) (y:=y) w
  have t := Sparse.train (cs:=back c) (y:=y) w
  rw [length,(Drain.phases (Stem.label q)).2.1,d,phase,←run_add,←run_add] at e
  rw [length,←run_add] at t
  exact ⟨f.pulse.trans d,⟨v.1,false,id,e.1⟩,⟨s,_,t⟩,e.2⟩

theorem deliver (m : Mode) (c : Port) (a q : Bool) (h : Held x (pass m c y) (Stem.packet a q)) :
    Stem.Cycle x y (following c (update m q a)) false := by
  have r := East.round (direct:=false) (y:=path c (finish y)) (launch m a q) h
  rw [layout] at r
  obtain ⟨p,w,t,s⟩ := route c (q:=update m q a) (y:=finish y) r
  have f := Fifo.returns s
  rw [←run_add] at p
  rw [←run_add,←run_add] at f
  have d : run x 69537 3=false :=
    (Stem.sample r 3 (by decide)).trans (Stem.layout a (update m q a) false).2.2
  exact ⟨p,by simp [Stem.vacant,d],w,t,f⟩

end Rule30.Penta.Toll.East.StrikeGrid.Fifo.Order
