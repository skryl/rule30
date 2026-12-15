import Rule30.CompassCaliperRead
import Rule30.CompassSwingTwin

/-!
A deterministic pushdown receiver. The finite part depends only on
the fixed table. Each letter of input may inspect the very top of a
single stack and replace it by a bounded string. No state contains
a coordinate, a depth, a tape length or an elapsed time.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Ledger
open CTS (Program)
open Queue (body)

abbrev Slot (p : Program) := Fin p.size

def rotate {p : Program} (i : Slot p) : Slot p :=
  ⟨(i.val+1)%p.size, Nat.mod_lt _ p.positive⟩

inductive Job (p : Program)
  | main (i : Slot p) (last : Bool)
  | survey (i : Slot p)

inductive Mode (p : Program)
  | seek (job : Job p) (second : Bool) (phase : Fin 7)
  | wait (i : Slot p)
  | stop
  | alarm

inductive Fee (p : Program)
  | zero
  | save
  | add (i : Slot p)

variable {p : Program}

def Fee.units : Fee p → Nat
  | .zero => 0
  | .save => 8
  | .add i => body (p.rules i)-8

structure Order (p : Program) where
  next : Mode p
  fee : Fee p := .zero

def start (j : Job p) : Mode p := .seek j false 0

def positive : Job p → Order p
  | .survey i => ⟨start (.survey i),.zero⟩
  | .main _ true => ⟨.alarm,.zero⟩
  | .main i false =>
    if body (p.rules i)=0 then ⟨start (.main (rotate i) true),.zero⟩
    else ⟨start (.survey i),.save⟩

def negative : Job p → Order p
  | .survey i => ⟨start (.survey i),.zero⟩
  | .main i _ => ⟨start (.main (rotate i) false),.zero⟩

def empty : Job p → Order p
  | .survey i => ⟨.wait i,.add i⟩
  | .main _ _ => ⟨.stop,.zero⟩

def record (j : Job p) (second : Bool) (r : Fin 7) : Order p :=
  if second then
    if r=1 then negative j else if r=4 then empty j else ⟨.stop,.zero⟩
  else if r=1 then positive j else if r=2 then ⟨.seek j true 0,.zero⟩
  else ⟨.stop,.zero⟩

inductive Letter
  | take
  | turn
  | bar
  | release
  | put
  | close

structure State (p : Program) where
  mode : Mode p
  stack : List Bool
  over : Bool := false
  fee : Fee p := .zero

def state (m : Mode p) (z : List Bool) : State p := ⟨m,z,false,.zero⟩

def order (o : Order p) (z : List Bool) : State p := ⟨o.next,z,false,o.fee⟩

def inc (r : Fin 7) : Fin 7 := ⟨(r.val+1)%7, Nat.mod_lt _ (by decide)⟩

/-- Gap comparison only pops true. Past the last true, the previous
width is inaccessible until the survey finishes. -/
def take (a : State p) : State p :=
  match a.mode with
  | .seek .. =>
    match a.stack with
    | true::t => {a with stack:=t}
    | _ => {a with over:=true}
  | _ => a

def turn (a : State p) : State p :=
  match a.mode with
  | .seek j b r =>
    if a.over then order (record j b (inc r)) a.stack
    else state (.seek j b (inc r)) a.stack
  | .wait _ => {a with stack:=a.stack.tail}
  | _ => a

def bar (a : State p) : State p :=
  {a with stack:=List.replicate a.fee.units false++a.stack}

def release (a : State p) : State p :=
  match a.mode, a.stack with
  | .wait i, [] => state (start (.main (rotate i) true)) []
  | _, _ => a

def put (a : State p) : State p :=
  match a.mode with
  | .seek .. => {a with stack:=true::a.stack}
  | _ => a

def tick (a : State p) : Letter → State p
  | .take => take a
  | .turn => turn a
  | .bar => bar a
  | .release => release a
  | .put => put a
  | .close => state a.mode a.stack

end Rule30.Rotor.Front.Pair.Compass.Ledger
