import Rule30.DoubleRelayBobbinUniversalPrimeDefs
import Rule30.TwoQuotientCompile

/-! A single finite table that interprets every finite two-counter program.
The program and configuration are supplied in one initial natural number.
The six prime exponents P, X, Y, I, S, T are the saved table, the two
source counters, the number of fields to skip, a working copy and scratch. -/
namespace Rule30.DoubleRelay.Bobbin.Universal
open Two
set_option Elab.async false

/-- Little-endian 0^n 1 followed by the bits of r. -/
def field : Nat → Nat → Nat
  | 0, r => 2*r+1
  | n+1, r => 2*field n r

def line (op yes no r : Nat) := field op (field yes (field no r))

variable {m : Nat}

def emit : Instr (Fin m) → Nat → Nat
  | .halt => line 0 0 0
  | .incX q => line 1 q.val 0
  | .incY q => line 2 q.val 0
  | .decX q r => line 3 q.val r.val
  | .decY q r => line 4 q.val r.val

def data (p : Fin m → Instr (Fin m)) := (List.ofFn p).foldr emit 0

def number (p : Fin m → Instr (Fin m)) (s : Config (Fin m)) :=
  pack (data p) s.x s.y (3*s.pc.val) 0 0

inductive Reader where
  | skip | op0 | op1 | op2 | op3 | op4 | discard | target
  deriving DecidableEq, Repr

inductive Stage where
  | copy | restore | seek
  | pair (r : Reader)
  | low (r : Reader)
  | back (r : Reader) (b : Bool)
  | upX | upY | downX | downY | write | clear | stop
  deriving DecidableEq, Repr

def dispatch : Reader → Bool → Stage
  | .skip, b => if b then .seek else .pair .skip
  | .op0, b => if b then .stop else .pair .op1
  | .op1, b => if b then .upX else .pair .op2
  | .op2, b => if b then .upY else .pair .op3
  | .op3, b => if b then .downX else .pair .op4
  | .op4, b => if b then .downY else .stop
  | .discard, b => if b then .pair .target else .pair .discard
  | .target, b => if b then .clear else .write

/-- The two numbers in each order are the divisor and multiplier minus one.
Pair consumes two S for one T. Low captures the remaining binary digit.
Back restores the quotient to S before dispatching that digit. -/
def interpreter : Quotient.Program Stage
  | .copy => some ⟨6,14,.copy,.restore⟩
  | .restore => some ⟨4,6,.restore,.seek⟩
  | .seek => some ⟨1,0,.pair .skip,.pair .op0⟩
  | .pair r => some ⟨8,4,.pair r,.low r⟩
  | .low r => some ⟨2,0,.back r true,.back r false⟩
  | .back r b => some ⟨4,2,.back r b,dispatch r b⟩
  | .upX => some ⟨0,10,.pair .target,.stop⟩
  | .upY => some ⟨0,12,.pair .target,.stop⟩
  | .downX => some ⟨10,0,.pair .target,.pair .discard⟩
  | .downY => some ⟨12,0,.pair .target,.pair .discard⟩
  | .write => some ⟨0,7,.pair .target,.stop⟩
  | .clear => some ⟨2,0,.clear,.copy⟩
  | .stop => none

def readers : List Reader := [.skip,.op0,.op1,.op2,.op3,.op4,.discard,.target]

def stages : List Stage :=
  [.copy,.restore,.seek,.upX,.upY,.downX,.downY,.write,.clear,.stop] ++
  readers.flatMap (fun r => [.pair r,.low r,.back r false,.back r true])

def alphabet : Quotient.Alphabet Stage where
  list := stages
  all j := by
    have a (r : Reader) : r ∈ readers := by cases r <;> decide
    cases j with
    | pair r | low r => exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨r,a r,by simp⟩)
    | back r b => exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨r,a r,by cases b <;> simp⟩)
    | _ => decide

def size : Nat := (Quotient.layout alphabet interpreter).length+1

def program : Fin size → Instr (Fin size) := Quotient.table alphabet interpreter

def entry : Fin size := (Quotient.initial alphabet interpreter (.copy,0)).pc

theorem loaded (n : Nat) :
    Quotient.initial alphabet interpreter (.copy,n) = (⟨entry,n,0⟩ : Config (Fin size)) :=
  rfl

end Rule30.DoubleRelay.Bobbin.Universal
