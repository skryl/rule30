import Rule30.CompassGrowthCounterRaceChaseClock

/-!
The station sees four fixed raw bits and whether the scout
is present. Commands reach only the walker at the station.
The spare field holds a bounded final delay during correction.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division.Store.Sum.Chase

structure Bits where
  four : Bool
  five : Bool
  six : Bool
  thirteen : Bool
  deriving DecidableEq, Repr

def taps (z : Row) : Bits := ⟨z 4,z 5,z 6,z 13⟩

inductive Action where | none | credit | start | reset
  deriving DecidableEq, Repr

def applyAction : Action → Pair → Pair
  | .none,z => z
  | .credit,z => arm z
  | .start,z => launch z
  | .reset,z => clear z

abbrev Spare := Fin 287

def spare (s r : Fin 13) : Spare :=
  ⟨11*(delay s r-count s r),by unfold delay count;split <;> omega⟩

def tail (y : Nat) := spare (phase y) (phase (y/13))

structure Order (p : Nat) where
  pc : Label p
  ticks : Nat
  act : Action
  save : Spare
  deriving DecidableEq, Repr

def go {p : Nat} (pc : Label p) (t : Nat) : Order p := ⟨pc,t,.none,0⟩

def fix {p : Nat} (s r : Fin 13) : Order p :=
  if count s r=0 then ⟨.first,11*delay s r,.reset,0⟩
  else ⟨adjustPC (sign s r) (count s r),11,.reset,spare s r⟩

def route (p : Nat) (b : Bits) (here : Bool) (e : Spare) : Label p → Order p
  | .check i =>
      if b.thirteen then (if b.six then go .first 157 else go .stop 1)
      else if b.six then go .stop 1 else go (.check (idx p (i.val+1))) 286
  | .first => if b.five then go .bonus 12 else go (.down (phase 1)) 11
  | .down r =>
      if b.five then (if b.four then go .stop 12 else go (.boot r) (11*(26-r.val)))
      else if (r.val+1)%13=0 then go .upX 1 else go (.down (Feedback.advance r)) 11
  | .upX => ⟨.down (phase 0),10,if b.six then .credit else .none,0⟩
  | .boot s => if here then ⟨.bonus,1,.reset,0⟩ else ⟨.upY s (phase 0),1,.start,0⟩
  | .reload s r => if here then fix s r else go (.upY s r) 1
  | .upY s r => go (.reload s (Feedback.advance r)) 142
  | .tune c i =>
      if c && b.five then go .stop 1
      else if i.val=0 then go .first (max 1 e.val)
      else ⟨adjustPC c i.val,11,.none,e⟩
  | q => go q 1

theorem bounded (p : Nat) (b : Bits) (v : Bool) (e : Spare) (q : Label p) :
    let d := (route p b v e q).ticks
    0<d ∧ d≤286 := by
  cases q <;> dsimp [route,go,fix,delay]
  all_goals repeat' first | omega | split | dsimp

def issue {p : Nat} (pc : Label p) (e : Spare) (team : Pair) (w : Row) :=
  route p (taps w) (arrived team) e pc

def arriveTeam {p : Nat} (o : Order p) (team : Pair) :=
  runWalk (applyAction o.act team) o.ticks

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division.Store.Sum.Chase
