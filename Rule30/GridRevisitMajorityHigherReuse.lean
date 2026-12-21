import Rule30.GridRevisitMajorityHigherPins

/-!
Every completed boolean instruction or subtraction produces the register for the next instruction. A forced register after any prefix controls the entire remaining program, including any number of further writes.
-/
namespace Rule30.Grid.Revisit.Majority
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field
open Twin.Stage
set_option maxHeartbeats 7000000
set_option maxRecDepth 9000
set_option Elab.async false

namespace Higher.Lever.Repeat
open LampStop.Borrow (Port)
open LampStop.Borrow.Script (Job code ticks)
open HiddenTile.Relay (put)

variable {k r : Nat} {w : List Nat} {d : Bool} {a : Tape} {u v : List Job}

def initial (a : Tape) (d : Bool) := d ^^ !a 0
def exec (a : Tape) (d : Bool) (u : List Job) :=
  LampStop.Borrow.Script.value (initial a d) u

theorem again (e : index k%2=0) (l : value w a=stride (span (code (u++v))) r)
    (d c : Bool) :
    let x := board k w d (code (u++v)) a
    let t := duration k w a + ticks u
    let p := place k w a - ↑(ticks u)
    let y := Rule30.run x t
    let z := put y (p+1) c
    y (p+1)=exec a d u ∧
    Port y p (exec a d u) (code v) ∧
    Rule30.run y (ticks v) (p-↑(ticks v)+1)=exec a d (u++v) ∧
    Port z p c (code v) ∧
    Rule30.run z (ticks v) (p-↑(ticks v)+1)=LampStop.Borrow.Script.value c v := by
  have q := LampStop.Borrow.Script.reach (enabled k w d (code (u++v)) a e l)
  rw [←run_add] at q
  have f := LampStop.Borrow.Script.final q
  rw [←LampStop.Borrow.Script.value_append] at f
  exact ⟨q.state,q,f,q.write c,LampStop.Borrow.Script.final (q.write c)⟩

def toggles (w : List Bool) := w.map fun b => Job.op 6 b

theorem flips (a : Bool) (u : List Bool) :
    LampStop.Borrow.Script.value (!a) (toggles u) =
    (!LampStop.Borrow.Script.value a (toggles u)) := by
  induction u generalizing a with
  | nil => rfl
  | cons b u ih =>
    have f : (Job.op 6 b).value (!a)=(!(Job.op 6 b).value a) := by
      cases a <;> cases b <;> decide
    rw [show toggles (b::u)=Job.op 6 b::toggles u from rfl,
      LampStop.Borrow.Script.value,LampStop.Borrow.Script.value,f,ih]

/-- The correction of one generated register flips the final cell even
after an arbitrary number of further XOR writes. -/
theorem reuse (e : index k%2=0) (z : List Bool)
    (l : value w a=stride (span (code (u++toggles z))) r) (d : Bool) :
    let x := board k w d (code (u++toggles z)) a
    let y := Rule30.run x (duration k w a + ticks u)
    let p := place k w a - ↑(ticks u)+1
    let m := ticks (toggles z)
    Rule30.run (put y p (!y p)) m (p-↑m) = (!Rule30.run y m (p-↑m)) := by
  have q := again (u:=u) (v:=toggles z) e l d (!exec a d u)
  dsimp only
  rw [q.1,show ∀p m : Int, p+1-m=p-m+1 by omega,
      q.2.2.2.2,q.2.2.1,exec,exec,flips,LampStop.Borrow.Script.value_append]

theorem triple {p : List LampStop.Borrow.Triple.Chain.Job} {s : List Diagonal.Digit}
    (e : index k%2=0)
    (l : value w a=stride (span (LampStop.Borrow.Triple.Chain.code p s)) r) (d : Bool) :
    let x := board k w d (LampStop.Borrow.Triple.Chain.code p s) a
    Port (Rule30.run x (duration k w a+LampStop.Borrow.Triple.Chain.ticks p))
      (LampStop.Borrow.Triple.Chain.seam (place k w a) p)
      (LampStop.Borrow.Triple.Chain.eval (initial a d) p) s := by
  have q := LampStop.Borrow.Triple.Chain.step
    (enabled k w d (LampStop.Borrow.Triple.Chain.code p s) a e l)
  rw [←run_add] at q
  exact q

end Higher.Lever.Repeat

end Rule30.Grid.Revisit.Majority
