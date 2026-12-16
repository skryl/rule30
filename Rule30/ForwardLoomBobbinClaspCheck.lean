import Rule30.ForwardLoomBobbinWrapResult

/-! An unrestricted inverse to Spool would have to join a
4343 entrance to a 4444 exit. A crossing demands a condition on
the left fringe. Zero is unconditional, one requires exit cursor
zero or two, and two is impossible. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Clasp
open Clone (Node)
open Spool (pulse high)
set_option Elab.async false

def tag (p : Tape) : Nat :=
  min 2 (match Clone.code p with
    | 42 | 311 | 322 | 411 | 412 | 420 | 431 | 1031 | 1041 | 1043
    | 1103 | 1104 | 1204 | 1243 | 1310 | 2004 | 2041 | 2203
    | 2231 | 3043 | 3104 | 3110 | 3234 | 3331 | 3332 | 3343
    | 3424 | 3442 | 3443 | 4110 | 4120 | 4200 | 4310 | 4413 | 4444 => 2
    | 1013 | 1344 | 2434 | 3122 | 3133 | 3233 | 4234 | 4312
    | 4330 | 4333 | 4334 => 1
    | _ => 0)

def capacity (x : Tape) :=
  let p := (Exact.sendFast 4 x).write
  if p == 0 || p == 2 then 1 else 0

def band (p : Tape) (d : Digit) :=
  if p == high then (if d == 2 then 1 else 2) else 0

def grade (v : Node) :=
  if v.2 == [] then tag v.1 else band v.1 (send 4 v.2).write

def east (p : Tape) (d : Digit) : Tape → Nat × Node
  | [] => (0,p,[])
  | r::w =>
    let a := Clone.arc p [r]
    let z := east a.1 (Exact.sendFast d a.2).write w
    (max (band p d) z.1,z.2.1,a.2++z.2.2)

def ahead (v : Node) :=
  east v.1 (Exact.sendFast (v.1.headD 0) v.2).write v.2

def upper : Nat → Node → Nat
  | 0,_ => 2
  | n+1,v =>
    if Wrap.frozen v then tag v.1 else
    let z := ahead v
    max z.1 (upper n z.2)

def west (q b : Tape) : Tape → Nat × Node
  | [] => (2,q,[])
  | r::w =>
    let z := west q (b++[r]) w
    let a := Seal.back z.2.1 [r]
    let d := if z.2.1 == pulse then capacity (z.2.2++(b++[r])) else 2
    (min d z.1,a.1,a.2++z.2.2)

def behind (v : Node) := west v.1 [] v.2

def lower : Nat → Node → Nat
  | 0,_ => 0
  | n+1,v =>
    if v.2 == [] then tag v.1 else
    let z := behind v
    min z.1 (lower n z.2)

def edge (u v : Node) :=
  let m := upper 59 v
  m == 0 || decide (m≤lower 53 u)

def splits (r : Digit) (p q x : Tape) : Tape → Bool
  | [] => true
  | c::y => (r != c || edge (p,x) (q,y)) && splits r p q (x++[c]) y

def profile (s : Tape) :=
  ([0,1,2,3,4] : Tape).all (fun r =>
    let a := Clone.arc s [r]
    splits r s a.1 [] a.2)

end Rule30.ForwardLoom.Bobbin.Fifo.Clasp
