import Rule30.ReturnProgram
import Rule30.FiniteDriver

/-!
Finite-state realizations of the control half-line transformations.
These machines are used to construct a periodic seed. There is no
external machine attached to the running orbit.
-/
namespace Rule30.MotionDriver
open Motion ReturnMemory Reflect
open FastReturn (rail glide shoulder)
open FiniteDriver (Machine bit joint)

def shift (q : Bool×Bool) : Machine where
  state := joint (bit q.1) (bit q.2)
  out s _ := s.1
  next s b := (localRule b s.1 s.2,s.1)

theorem shift_ok (q : Bool×Bool) (y : Tape) :
    (shift q).run y=fun i => (Latched.pairs y q i).1 := by
  have e (i : Nat) : (shift q).history y i=Latched.pairs y q i := by
    induction i with
    | zero => rfl
    | succ i ih => rw [Machine.history,ih];rfl
  funext i
  rw [Machine.run,e]
  rfl

def emit : Script → Machine
  | [] => Machine.identity
  | q::qs => (shift q).comp (emit qs)

theorem emit_ok (qs : Script) (y : Tape) : (emit qs).run y=code y qs := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    rw [emit,Machine.combine,shift_ok,ih]
    rfl

def load : List Bool → Machine
  | [] => Machine.identity
  | b::bs => (Machine.latch b).comp (load bs)

theorem load_ok (bs : List Bool) (y : Tape) : (load bs).run y=place y bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [load,Machine.combine,ih]
    funext i
    cases i <;> rfl

/-- Ignore the first input and use later inputs as an inverse Rule 30
scan. Its initial zero gives the required one-tick delay. -/
def follow : Machine where
  state := joint (bit true) (joint (bit false) (bit false))
  out s b := bif s.1 then false else localRule b s.2.1 s.2.2
  next s b := (false,bif s.1 then (false,false) else (localRule b s.2.1 s.2.2,s.2.1))

theorem follow_ok (y : Tape) : follow.run y=code (skip y) [(false,false)] := by
  have e (i : Nat) : follow.history y (i+1)=
      (show follow.state.Val from (false,Latched.pairs (skip y) (false,false) i)) := by
    induction i with
    | zero => rfl
    | succ i ih => rw [Machine.history,ih];rfl
  funext i
  cases i with
  | zero => rfl
  | succ i => rw [Machine.run,e];rfl

def out : Machine := (emit (words 9 509 0)).comp follow

theorem out_ok (y : Tape) : out.run y=ReturnMemory.launch y := by
  rw [out,Machine.combine,follow_ok,emit_ok]
  rfl

def leave : Nat → Machine
  | 0 => Machine.identity
  | k+1 => out.comp (leave k)

theorem leave_ok (k : Nat) (y : Tape) : (leave k).run y=departing y k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [leave,Machine.combine,ih,out_ok,departing]

def approach : Nat → Machine
  | 0 => Machine.identity
  | m+1 => (load shoulder).comp ((emit glide).comp (approach m))

theorem approach_ok (m : Nat) (y : Tape) : (approach m).run y=rail y m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [approach,Machine.combine,load_ok,Machine.combine,emit_ok,ih,rail]

def reflect : Machine := (emit ReturnMemory.turn).comp ((load join).comp (emit back))

theorem reflect_ok (y : Tape) : reflect.run y=reverseAt y := by
  rw [reflect,Machine.combine,emit_ok,Machine.combine,load_ok,emit_ok,reverseAt]

def gate (g : Gate) : Machine :=
  (load g.front).comp ((emit g.script).comp (load g.rear))

theorem gate_ok (g : Gate) (y : Tape) : (gate g).run y=g.load y := by
  rw [gate,Machine.combine,load_ok,Machine.combine,emit_ok,load_ok,Gate.load]

def instruction (c : Cmd) : Machine :=
  (gate c.gate).comp ((leave c.outward).comp (reflect.comp (approach c.radius)))

theorem instruction_ok (c : Cmd) (y : Tape) : (instruction c).run y=c.load y := by
  rw [instruction,Machine.combine,gate_ok,Machine.combine,leave_ok,
    Machine.combine,approach_ok,reflect_ok]
  rfl

def build : List Cmd → Machine
  | [] => Machine.identity
  | c::u => (instruction c).comp (build u)

theorem build_ok (u : List Cmd) (y : Tape) : (build u).run y=program y u := by
  induction u with
  | nil => rfl
  | cons c u ih => rw [build,Machine.combine,instruction_ok,ih,program]

theorem delayed (c : Cmd) (u : List Cmd) : (build (c::u)).delayed := by
  rw [build,instruction,gate]
  apply Machine.delayed.comp
  apply Machine.delayed.comp
  apply Machine.delayed.comp
  cases c.gate with
  | hold => exact (Machine.hold _).comp _
  | nand s => exact (Machine.hold _).comp _

end Rule30.MotionDriver
