import Rule30.MarchMaskResult

namespace Rule30.MovingReel.March.Choice
open Mask (Gates plan)
open Log (Tape)
open Tap (ask drive)
open Toggle (frame boot)
set_option maxRecDepth 7000
set_option maxHeartbeats 900000
set_option Elab.async false

variable {n k j : Nat} {a b q : Bool}

/-!
A query emits one of two bits using the current carry. Its last
write sets the net change in the carry. All four writes and all
four gate functions are independent of the carry.
-/
structure Query where
  low : Bool
  high : Bool
  last : Bool

def Query.out (r : Query) (q : Bool) := if q then r.high else r.low
def Query.next (r : Query) (q : Bool) := q ^^ r.high ^^ r.last

abbrev Script := Nat → Query
def program (automatic : Bool) : Gates := fun i=>
  match i%4 with
  | 0 => fun _ b=> !b
  | 1 => fun a _=> !a
  | 2 => if automatic then fun a b=>a && !b else fun a b=> !(a || b)
  | _ => if automatic then fun a _=> !a else fun a b=>a ^^ b
def line (s : Script) : Tape := fun i=>
  match i%4 with
  | 1 => (s (i/4)).high
  | 3 => (s (i/4)).last
  | _ => (s (i/4)).low

def carry (s : Script) (q : Bool) : Nat → Bool
  | 0 => q
  | k+1 => (s k).next (carry s q k)

abbrev Pair := Bool × Bool
def issued (mode : Bool) (c v : Bool) := if mode then c ^^ v else v
def put (mode : Bool) (f : Fifo.Gate) (v : Bool) (u : Pair) : Pair :=
  let c := f u.1 u.2
  (!c,u.2 ^^ issued mode c v)

def state (mode : Bool) (s : Script) (q : Bool) : Nat → Pair
  | 0 => (false,q)
  | i+1 => put mode (program mode i) (line s i) (state mode s q i)

def gate (m : Bool) (k : Nat) (u : Pair) := program m k u.1 u.2

def evaluate (m : Bool) (r : Query) (u : Pair) :=
  let a := put m (program m 0) r.low u
  let b := put m (program m 1) r.high a
  let c := put m (program m 2) r.low b
  let d := put m (program m 3) r.last c
  (if m then gate m 2 b ^^ r.low else gate m 3 c,d.2)

theorem logic (m : Bool) (r : Query) (u : Pair) :
    evaluate m r u=(r.out u.2,r.next u.2) := by
  obtain ⟨x,y,z⟩ := r
  obtain ⟨a,b⟩ := u
  cases m <;> cases a <;> cases b <;> cases x <;> cases y <;> cases z <;> rfl

end Rule30.MovingReel.March.Choice
