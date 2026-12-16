import Rule30.MovingReelRecastOrbit

/-!
The first difference between two stored words has a literal
physical address. All continuations farther down the line are free.
-/
namespace Rule30.MovingReel.Recast
open HiddenTile.Ivy.Fifo (Word)
open Ballot (Code seed push probe line)
open Sand (Difference)
open Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race hiding seed
open Cancel.Feedback.Cascade (load pull splice)

variable {u v : Code} {x y : Row} {j : Int}

theorem pulseFour (v : Code) : run (Gauge.put true (seed v)) 132 4=false := by
  have f := Cancel.Feedback.trace 0 2 (t:=314+132) (d:=11) (by decide) (by decide) 4 (by decide)
  rw [show (19:Int)-↑(11:Nat)-↑(4:Nat)=4 by decide,Gauge.lowSignal] at f
  rw [(Ballot.mount _ _).above (by decide),Gauge.wire,if_pos rfl,
    Cancel.Feedback.Cascade.reference,←run_add,f]
  decide +kernel

theorem over (b : Bool) (u : Code) (l : 5<j) :
    run (seed (some b::u)) 132 j=run Gauge.base 132 j := by
  cases b
  · rw [seed,push,Ballot.shadow _ (by omega),Gauge.approach _ _ (by omega)]
  rw [seed,push,(Ballot.mount _ _).above (by omega),Gauge.wire,if_pos rfl,
    Cancel.Feedback.Cascade.reference,←run_add,
    Cancel.Feedback.behind 0 2 (by change (-441:Int)+(314+132:Nat)<j;omega)]
  rw [Gauge.base,←run_add]

theorem initialBit (u v : Code) :
    Difference (seed (some false::u)) (seed (some true::v)) (-129) := by
  have a := Ballot.read (some false) (seed u)
  have b := Ballot.read (some true) (seed v)
  rw [show (-129:Int)=3-↑(132:Nat) by decide]
  refine Difference.before (r:=-40) (k:=132) (i:=3) ?_ (fun _ h=>by rw [Ballot.clear _ _ h,Ballot.clear _ _ h])
  constructor
  · rw [seed,seed,a.2,b.2];decide
  intro j l
  by_cases q : 5<j
  · rw [over _ _ q,over _ _ q]
  by_cases m : j=5
  · rw [m,seed,seed,a.1,b.1];rfl
  rw [show j=4 by omega,seed,seed,push,push,pulseFour,
    Ballot.shadow _ (by decide),Gauge.deliver]
  decide +kernel

theorem back (b : Option Bool) (q : Difference (seed u) (seed v) j) (l : j≤ -40) :
    Difference (seed (b::u)) (seed (b::v)) (j-143) := by
  have s : Difference (load (line b) 143 (seed u)) (load (line b) 143 (seed v)) (j-↑(143:Nat)) := by
    apply Difference.before (r:=-183) _ (fun i m=>by
      have a := (pull (line b) 143 (seed u)).2 0 (by decide) i (by omega)
      have g := (pull (line b) 143 (seed v)).2 0 (by decide) i (by omega)
      exact a.trans g.symm)
    rw [(pull _ _ _).1,(pull _ _ _).1]
    constructor
    · rw [splice,splice,if_pos l,if_pos l];exact q.1
    intro i m
    rw [splice,splice]
    split
    · exact q.2 _ m
    rfl
  constructor
  · rw [seed,seed,Ballot.strip _ _ _ (by omega),Ballot.strip _ _ _ (by omega)]
    exact s.1
  intro i m
  by_cases t : i<6
  · rw [seed,seed,Ballot.strip _ _ _ t,Ballot.strip _ _ _ t]
    exact s.2 _ m
  rw [Ballot.clear _ _ (by omega),Ballot.clear _ _ (by omega)]

def location (i : Nat) : Int := -129-143*↑i

theorem address (w : Code) (u v : Code) :
    Difference (seed (w++some false::u)) (seed (w++some true::v)) (location w.length) := by
  induction w with
  | nil => exact initialBit _ _
  | cons b w ih =>
    rw [List.cons_append,List.cons_append,List.length_cons,
      show location (w.length+1)=location w.length-143 by unfold location;omega]
    exact back b ih (by unfold location;omega)

theorem digit (w : Code) (u : Code) (b : Bool) :
    let j := location w.length
    seed (w++some b::u) j=(seed (w++[some false]) j ^^ b) := by
  dsimp only
  cases b
  · have q := (address w u []).1
    have t := (address w [] []).1
    exact (by decide : ∀x y z : Bool,x≠z → y≠z → x=(y ^^ false)) _ _ _ q t
  have q := (address w [] u).1
  exact (by decide : ∀x y : Bool,x≠y → y=(x ^^ true)) _ _ q

theorem raw {z : Row} {b : Bool} {w t : Word} (a : Stores z (w++b::t) u) :
    let j := location w.length
    z j=(seed (w.map some++[some false]) j ^^ b) := by
  dsimp only
  rw [Stores,record,List.map_append,List.append_assoc,List.append_assoc] at a
  rw [a.1 _ (by unfold location;omega),List.map_cons,List.cons_append,
    ←show (w.map some).length=w.length from List.length_map some,digit]

end Rule30.MovingReel.Recast
