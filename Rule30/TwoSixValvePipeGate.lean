import Rule30.TwoSixValvePipeRead

/-!
A command is selected by the echo on the first active digit.
Once a port is ready, each digit request uses actual samples from
the moving header at this new time, with the earlier operands
supplied by shift registers.
-/
namespace Rule30.Two.Six.Valve.Pipe
open Ray (Table Label)
open Ray.Field (Board Calibrated)
open Log (address Holds)

def branch {m : Nat} (s : Board) (u : Port) (p : Table m) (pc : Label m) (j : Nat) :=
  let i := address (Ray.ROM.length m) j
  let x := parity s u i
  let y := raw s u (i+2) || (raw s u (i+1) ^^ x)
  choose pc (p pc) (if Ray.selects (p pc) then x else y)

def Put (s : Board) (mode : Mode) (x y z : Nat) (u v : Port) :=
  let q := ALU.route mode x y z
  let start := s.after u.now
  Move s u (q.lo.time start) (q.result start) v

def nextBit (s : Board) (u : Port) (o j k : Nat) :=
  if k=0 then 0 else letter s u o (j+1)

inductive Flow (s : Board) (o : Nat) (mode : Mode) :
    Port → Nat → Nat → Nat → Port → Prop where
  | last {x j : Nat} {u v : Port} : Put s mode x 0 0 u v → Flow s o mode u x j 0 v
  | more {x j k : Nat} {u v z : Port} :
      Put s mode x (letter s u o j) (nextBit s u o j k) u v →
      Flow s o mode v (letter s u o j) (j+1) k z →
      Flow s o mode u x j (k+1) z

variable {s : Board} {o a b i x y z j k : Nat} {w : List Nat} {mode : Mode} {u v f : Port}

theorem selected {m : Nat} (h : Calibrated s) (l : 2≤i)
    (p : Table m) (pc : Label m) (g : Log.cell (s.after a) (Ray.ROM.length m) j<6) :
    branch s (station s i a) p pc j=
      select pc (Log.cell (s.after a) (Ray.ROM.length m) j) (p pc) := by
  simp only [branch,parity_eq h l,raw_eq h]
  have e : ∀ x y z t : Bool, Log.triple x y z<6 →
      (if t then x else z || (y ^^ x))=zero (Log.triple x y z) t := by decide
  rw [e _ _ _ _ g,Valve.selection]
  rfl

theorem stored (h : Calibrated s) (r : Head s) (g : Holds (s.after a) o w)
    (l : 10≤address o w.length) (mode : Mode) (p : x<6) (q : y<6) (f : z<6) :
    Put s mode x y z (station s (address o w.length) a)
      (station s (address o (w++[gate mode x y z]).length) (arrival s o a (gate mode x y z))) := by
  have d : gate mode x y z<7 := Nat.lt_trans (bounded mode p q) (by decide)
  let t := a+address o w.length
  have e := ALU.timing (r.after h t) mode p q f
  change Move s _ ((ALU.route mode x y z).lo.time (s.after t))
    ((ALU.route mode x y z).result (s.after t)) _
  rw [ALU.computed (h.after t) (r.after h t) mode p q f]
  exact detected h g l d e.late

theorem Put.unique (p : Put s mode x y z u v) (q : Put s mode x y z u f) : v=f :=
  Move.unique p q

theorem Flow.unique (p : Flow s o mode u x j k v) (q : Flow s o mode u x j k f) : v=f := by
  induction p with
  | last h => cases q with | last g => exact h.unique g
  | more h _ ih =>
    cases q with
    | more g r =>
      rw [←h.unique g] at r
      exact ih r

end Rule30.Two.Six.Valve.Pipe
