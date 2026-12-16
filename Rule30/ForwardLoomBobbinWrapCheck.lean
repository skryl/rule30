import Rule30.ForwardLoomBobbinSealCheck

/-! A second look at the right side of a crossing. A nonempty
increment cannot vanish at unchanged phases. Only the trivial
identity at phase four permits a fifth consecutive four. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Wrap
open Clone (Node)
set_option Elab.async false

def four : Tape := [4,4,4,4]

def alphabet (q : Tape) :=
  ([0,1,2,4] : Tape).filter (fun r=>decide (0<Clone.fee (Clone.guess q) r))

def frozen (v : Node) :=
  v.2 == [] || (Seal.inside (alphabet v.1) v.2 && Seal.wall v.1 (alphabet v.1))

def fresh (v : Node) :=
  v.2 == [] || Clone.advance v != (v.1,[])

def span : Nat → Node → Bool
  | 0,_ => true
  | n+1,v => fresh v && span n (Clone.step v)

/-- The extra cursor d follows the descendants of the consumed
prefix. At a column with phases 4444 this is exactly the write
position after the first sweep of the remaining increment. -/
def trail (p : Tape) (d : Digit) : Tape → Bool × Node
  | [] => (true,p,[])
  | r::w =>
    let a := Clone.arc p [r]
    let z := trail a.1 (Exact.sendFast d a.2).write w
    ((p != four || d != 4) && z.1,z.2.1,a.2++z.2.2)

def visit (v : Node) :=
  trail v.1 (Exact.sendFast (v.1.headD 0) v.2).write v.2

/-- For extinction to happen within a generation, two full
generations from its start must already be empty. Thus only
the last two require the individual-letter inspection. -/
def monitor : Nat → Node → Bool
  | 0,v => frozen v && v.1 != four
  | n+1,v =>
    if frozen v then v.1 != four else
    let t := visit v
    t.1 && (((visit t.2).2.2 != [] || span v.2.length v) && monitor n t.2)

def check (r : Digit) (p x q y : Tape) :=
  (p == four && r == 1 && x == [] && q == four && y == []) ||
  monitor 58 (q,y)

def splits (r : Digit) (p q x : Tape) : Tape → Bool
  | [] => true
  | c::y => (r != c || check r p x q y) && splits r p q (x++[c]) y

def profile (s : Tape) :=
  ([0,1,2,3,4] : Tape).all (fun r =>
    let a := Clone.arc s [r]
    splits r s a.1 [] a.2)

end Rule30.ForwardLoom.Bobbin.Fifo.Wrap
