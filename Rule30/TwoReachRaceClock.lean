import Rule30.TwoReachRaceSource

/-!
A fixed list of five-cycle instructions applied at every source
step. Each instruction is guarded by the live first-halt test on
one of the two programs. A block closes with five low slots, so an
unoccupied time interval is physically indistinguishable from idle.
-/
namespace Rule30.Two.Reach.Race
open Barrington (Pin Script Cycle)
open Feedback.Five (State eval compose packet)
open Feedback.Five.Serial (Input words)
variable {d e : Shape}

inductive Op where
  | left (rot : Cycle)
  | right (rot : Cycle)
  deriving DecidableEq, Repr

def Op.run (u v : Bool) (s : State) : Op → State
  | .left rot => rot.effect u s
  | .right rot => rot.effect v s

abbrev Plan := List Op

def apply (p : Plan) (u v : Bool) (s : State) := p.foldl (Op.run u v) s

inductive Wire (d e : Shape) where
  | left (pin : Pin (Paths.Atom d.m))
  | right (pin : Pin (Paths.Atom e.m))

def wires (d e : Shape) (h : Nat) : Op → Script (Wire d e)
  | .left rot => (d.script h rot).map (fun p => .ask (.left p))
  | .right rot => (e.script h rot).map (fun p => .ask (.right p))

/-- Both outer marker constants are low. Inner literal constants
are still evaluated as written, inside their respective source. -/
def value (x : Job d) (y : Job e) : Pin (Wire d e) → Bool
  | .ask (.left p) => Barrington.read x.read p
  | .ask (.right p) => Barrington.read y.read p
  | _ => false

def stages (d e : Shape) (p : Plan) : First.Flow.Stages (Wire d e) :=
  fun h => p.flatMap (wires d e h) ++ [.low,.low,.low]

def code (d e : Shape) (p : Plan) := First.Flow.series (stages d e p)
def count (d e : Shape) (p : Plan) := First.Flow.count (stages d e p)
def tick (d e : Shape) (p : Plan) (h : Nat) := 39*count d e p h
def origin (d e : Shape) (p : Plan) (h : Nat) : Int := -18*↑(count d e p h)

variable (x : Job d) (y : Job e)

def feed (p : Plan) : Input := fun k => value x y (First.Flow.pin (stages d e p) k)
def row (p : Plan) (s : State) := First.Dense.row (feed x y p) s

def trace (p : Plan) (s : State) : Nat → State
  | 0 => apply p (x.hit 0) (y.hit 0) s
  | h+1 => apply p (x.hit (h+1)) (y.hit (h+1)) (trace p s h)

theorem one (h : Nat) (g : Op) (s : State) :
    eval ((wires d e h g).map (value x y)) s=Op.run (x.hit h) (y.hit h) s g := by
  cases g with
  | left rot => rw [wires,List.map_map];exact x.act h rot s
  | right rot => rw [wires,List.map_map];exact y.act h rot s

theorem execute (h : Nat) (p : Plan) (s : State) :
    eval ((p.flatMap (wires d e h)).map (value x y)) s=apply p (x.hit h) (y.hit h) s := by
  induction p generalizing s with
  | nil => rfl
  | cons g p ih =>
    rw [List.flatMap_cons,List.map_append,compose,one,ih]
    rfl

theorem closed (h : Nat) (p : Plan) (s : State) :
    eval (((stages d e p h)++First.Flow.mark).map (value x y)) s=
      apply p (x.hit h) (y.hit h) s := by
  rw [stages,List.append_assoc,List.map_append,compose,execute]
  exact First.Resident.rotate _ 5 rfl

theorem aligned (p : Plan) (h : Nat) :
    words (feed x y p) (count d e p h)=(code d e p h).map (value x y) := by
  unfold words
  apply List.ext_getElem (by rw [List.length_map,List.length_range,List.length_map];rfl)
  intro i u v
  rw [List.length_map,List.length_range] at u
  rw [List.getElem_map,List.getElem_range,feed,First.Flow.stable _ u,
    List.getElem?_eq_getElem u,List.getElem_map]
  rfl

theorem compiled (p : Plan) (s : State) (h : Nat) :
    eval ((code d e p h).map (value x y)) s=trace x y p s h := by
  induction h with
  | zero => exact closed x y 0 p s
  | succ h ih =>
    rw [code,First.Flow.series,List.append_assoc,List.map_append,compose,closed,
      ← code,ih,trace]

theorem physical (p : Plan) (s : State) (h i : Nat) (l : i<8) :
    run (row x y p s) (tick d e p h) (origin d e p h+i) =
      (packet (trace x y p s h)).testBit i := by
  have a := First.Dense.bit (feed x y p) s (count d e p h) i l
  rw [aligned,compiled] at a
  rw [origin,show -18*↑(count d e p h)+(i:Int)=i-18*↑(count d e p h) by omega]
  exact a

/-- This raw command is a literal of at most one source. -/
theorem wire (p : Plan) (s : State) (i : Nat) :
    run (row x y p s) (39*i) (-18*(i:Int)-1)=
      value x y (First.Flow.pin (stages d e p) i) :=
  First.Dense.launch _ _ _

end Rule30.Two.Reach.Race
