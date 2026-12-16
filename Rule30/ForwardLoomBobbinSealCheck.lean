import Rule30.ForwardLoomBobbinSeal

/-! Finite witnesses for the two sides of a pivot letter. The
optional closed alphabets certify that a backwards search cannot
drain to a balanced prefix. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Seal
open Clone (Node arc accept)
set_option Elab.async false

def shield (s : Tape) : Tape :=
  match Clone.code s with
  | 444 | 4440 => [0,1,2]
  | 3434 | 4044 | 20034 => [1,2,4]
  | 4343 | 4404 | 20043 => [0,1,4]
  | 4140 => [2]
  | 414 | 4041 => [1]
  | 1404 => [0]
  | 4444 => [0,1,2,4]
  | _ => []

def inside (a w : Tape) := w != [] && w.all (fun r => a.contains r)

def wall (s a : Tape) :=
  a.all (fun r =>
    let z := arc s [r]
    z.1 == s && inside a z.2)

def blocked (u : Node) :=
  let a := shield u.1
  inside a u.2 && wall u.1 a

def retreat (u : Node) := back u.1 u.2

def testLeft (target : Tape) : Nat → Node → Bool
  | 0,u => blocked u || (u.2 == [] && fits u.1 target)
  | n+1,u =>
    if u.2 == [] then fits u.1 target
    else blocked u || testLeft target n (retreat u)

def judge (u v : Node) :=
  (v.2 == [] || !fits (prev v.1) v.1) &&
  (paint v.1 == [] || testLeft v.1 53 u)

def testRight (u : Node) : Nat → Node → Bool
  | 0,v => judge u v
  | n+1,v =>
    if accept v then judge u v
    else testRight u n (Clone.advance v)

def splits (r : Digit) (p q : Tape) (x : Tape) : Tape → Bool
  | [] => true
  | c::y => (r != c || testRight (p,x) 58 (q,y)) && splits r p q (x++[c]) y

def profile (s : Tape) :=
  ([0,1,2,3,4] : Tape).all (fun r =>
    let a := arc s [r]
    splits r s a.1 [] a.2)

end Rule30.ForwardLoom.Bobbin.Fifo.Seal
