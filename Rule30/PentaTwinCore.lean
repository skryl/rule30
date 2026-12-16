import Rule30.PentaCounterCost

/-! The two forward wings share a single test location. Their mirrors
occur in reverse order after it. This first layer describes a scan
before adding blank cells for a data-independent growth rate. -/
namespace Rule30.Penta.Twin
set_option Elab.async false
open Counter (Letter expand numeral zero Program)
open Counter.Letter

inductive Cell where
  | val (reg : Bool) (d : Letter)
  | edge (reg : Bool)
  deriving DecidableEq, Repr

inductive Action where
  | hold | grow | test
  deriving DecidableEq, Repr

variable {Q : Type}

def action (r : Bool) : Two.Instr Q → Action
  | .incX _ => if r then .hold else .grow
  | .incY _ => if r then .grow else .hold
  | .decX .. => if r then .hold else .test
  | .decY .. => if r then .test else .hold
  | .halt => .hold

def flag (s : Two.Config Q) : Two.Instr Q → Bool
  | .decX .. => zero s.x
  | .decY .. => zero s.y
  | _ => false

def run (r : Bool) (w : List Letter) := w.map (Cell.val r)

def part (r b : Bool) (n : Nat) : List Cell :=
  let v := run r (numeral b n)
  if b then .edge r :: v else v ++ [.edge r]

def half (s : Two.Config Q) (b : Bool) :=
  let x := part false b s.x
  let y := part true b s.y
  if b then y ++ x else x ++ y

def Cell.reg : Cell → Bool
  | .val r _ | .edge r => r

inductive Flow where
  | free (out : Bool → List Cell)
  | jump (fromBit : Bool)

def Flow.ok (q : Bool) : Flow → Bool
  | .free _ => true
  | .jump t => q==t

def Flow.move (q : Bool) : Flow → Bool
  | .free _ => q
  | .jump t => !t

def Flow.output (q : Bool) : Flow → List Cell
  | .free f => f q
  | .jump _ => []

def restore (r b q : Bool) : List Cell :=
  if q then
    if b then [.edge r,.val r L] else [.val r L,.edge r]
  else [.edge r]

def effect (b : Bool) : Action → Cell → Flow
  | .test,.val _ L => .jump b
  | .test,.val _ R => .jump (!b)
  | .test,.val r U => .free fun q => [.val r (if q then R else L)]
  | .test,.val r V => .free fun q => [.val r (if q then V else U)]
  | .test,.edge r => .free (restore r b)
  | .grow,.val r d => .free fun _ => run r (expand b d)
  | _,c => .free fun _ => [c]

def flow (op : Two.Instr Q) (b : Bool) (c : Cell) := effect b (action c.reg op) c

def raw (op : Two.Instr Q) (b : Bool) : Controller Cell where
  ok q c := (flow op b c).ok q
  move q c := (flow op b c).move q
  output q c := (flow op b c).output q
  wrap _ := !b
  last _ := false

end Rule30.Penta.Twin
