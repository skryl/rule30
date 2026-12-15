import Rule30.ForwardLoomAnchor

/-! Both inverse horizons, both cuts, the source basis and the
literal shifts available for each tape position are length-only.
There is no extraction of an arrival tick. -/
namespace Rule30.ForwardLoom.Anchor
open HiddenTile.Fir (view)
open Ruler (frame)
open Rotor.Front.Pair.Compass.Queue (launch body formula)
open Sieve (depth oneField otherField flag)
open Toll (period)

def shift : Nat → Row → Toll.Bits → Row
  | _, x, [] => x
  | p, x, b::w =>
    shift (p*8) (if b then frame x (p*6) else frame x (p*4)) w

def advance (x : Row) (w : Toll.Bits) := shift period (frame x period) w

def port (d : Nat) := Sieve.Gate.pin (Sieve.order d)
def cut (d : Nat) := Toll.ray d+HiddenTile.Elm.site (Toll.date d)
def horizon (d : Nat) := period*Sieve.rank d
def phase (d : Nat) (b : Bool) := if b then 0 else Sieve.gap d

def stock (d : Nat) (b : Bool) :=
  view ((Sieve.basis d).row (phase d b)) ((Sieve.basis d).tap (Sieve.address d+1)-cut d)

def stencil (d : Nat) (u v : Toll.Bits) :=
  Weave.place (fun _ => false) (cut d+↑(horizon d)-957) (Toll.line (Toll.script d u v))

def wire (d : Nat) (u v : Toll.Bits) (b : Bool) :=
  mount (stock d b) (horizon d) (cut d+↑(horizon d)) (stencil d u v)

def east (d : Nat) (u v : Toll.Bits) (b : Bool) :=
  advance (wire d u v b) (Sieve.raw d u v true)

def west (u v : Toll.Bits) := Sieve.Gate.panel (fun _ => false) (Mirror.masks u v)

def base (d : Nat) (u v : Toll.Bits) (b : Bool) :=
  mount (east d u v b) (Toll.clock d) (port d) (west u v)

def physical (d : Nat) (u v : Toll.Bits) (b : Bool) :=
  view (base d u v b) (HiddenTile.Elm.site (Toll.date d))

def compile (w : Toll.Bits) :=
  physical (depth w) (oneField (depth w) w) (otherField (depth w) w) (flag w)

def code := Sieve.fixed compile (fun w => Toll.span (depth w))

theorem shifted (p : Nat) (x : Row) (w : Toll.Bits) :
    shift p x w=frame x (p*body w) := by
  induction w generalizing p x with
  | nil => simp only [shift,body,Nat.mul_zero,Ruler.origin]
  | cons b w ih =>
    rw [shift,ih,body,Nat.mul_add p _ (8*body w),←Nat.mul_assoc]
    cases b <;> rw [Ruler.add] <;> rfl

theorem advanced (x : Row) (w : Toll.Bits) :
    advance x w=frame x (period*launch 0 w) := by
  rw [advance,shifted,←Ruler.add,formula,Nat.pow_zero,Nat.one_mul,Nat.mul_add,
    Nat.mul_one,Nat.add_comm]

end Rule30.ForwardLoom.Anchor
