import Rule30.DoubleRelayFixedSource

/-!
Clocked blocks for the binary Fold program. A marker at the beginning
of each power-of-two block determines which groups are active. A
single pending flag reserves the final positive X unit for a fixed
slot at the end of the transfer.
-/
namespace Rule30.Two.Feedback.Five.Watch.Fold.Blocks
open Wire (Tape At flow)
open Fixed (Fit Clear Bits)

def work := Part.debit 0 1 false
def center (b : Bool) := Part.debit 0 0 b
def give := Part.credit 1 0
def last := Part.credit 0 0

inductive Token where
  | hear (b : Bool)
  | idleY
  | idleX
  | use (k : Part)

abbrev Path := List Token

def header (b : Bool) : Tape := [Fixed.digit b,Fixed.digit b]

def Token.tape : Token → Tape
  | .hear b => header b
  | .idleY => unit
  | .idleX => back
  | .use k => k.block

def Token.role : Token → List Part
  | .use k => [k]
  | _ => []

def stream (p : Path) := p.flatMap Token.tape
def roles (p : Path) := p.flatMap Token.role
def clean (ks : List Part) := ks.flatMap Part.block

theorem streamJoin (p r : Path) : stream (p++r)=stream p++stream r :=
  List.flatMap_append

theorem rolesJoin (p r : Path) : roles (p++r)=roles p++roles r :=
  List.flatMap_append

theorem expand (o : Token) (p : Path) :
    stream (o::p)=o.tape++stream p := rfl

theorem transparent (b : Bool) : Clear (header b) := by
  intro q;cases b <;> cases q <;> rfl

theorem fits (p : Path) : Fit (clean (roles p)) (stream p) := by
  induction p with
  | nil => exact .stop
  | cons o p ih =>
    cases o with
    | use k => exact ih.prefix k.block
    | idleY => exact .extra unitBit ih
    | idleX => exact .extra backBit ih
    | hear b => exact .extra (transparent b) ih

def earn (b : Bool) (size : Nat) := List.replicate size (if b then Token.use work else .idleY)

def pay (b seen : Bool) (size : Nat) : Path :=
  if b then
    if seen then List.replicate size (.use give)
    else .idleX::List.replicate (size-1) (.use give)
  else List.replicate size .idleX

def ys : Bits → Nat → Path
  | [],_ => []
  | b::bs,j => .hear b::(earn b j++ys bs (2*j))

def xs : Bits → Nat → Bool → Path
  | [],_,_ => []
  | b::bs,j,seen => .hear b::(pay b seen j++xs bs (2*j) (seen || b))

def any (bs : Bits) := bs.any id

def middle (enabled b : Bool) := if enabled then Token.use (center b) else .idleY
def close (active : Bool) := if active then Token.use last else .idleX

structure Readout where
  left : Bits
  bit : Bool
  right : Bits

def route : List Readout → Bool → Path
  | [],_ => [.use .finish]
  | r::rs,enabled =>
    ys r.left 1 ++ [.hear r.bit,middle enabled r.bit] ++ xs r.right 1 false ++
      [close (any r.right)] ++ route rs (any r.right)

def records : Bits → List Readout
  | [] => []
  | b::bs => ⟨bs,b,bs⟩::records bs

def plan (bs : Bits) (enabled : Bool) := route (records bs) enabled

end Rule30.Two.Feedback.Five.Watch.Fold.Blocks
