import Rule30.ForwardLoomBobbinClone

/-! A proposed terminal meter is accepted only after its five
one-letter tests pass for the actual phase vector. The search
table supplies no assumptions about the queue. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Clone
set_option Elab.async false

def code : Tape → Nat
  | [a,b,c,d] => 1000*a.val+100*b.val+10*c.val+d.val
  | [a,b,c] => 10000+100*a.val+10*b.val+c.val
  | [a,b] => 20000+10*a.val+b.val
  | _ => 0

def guess (s : Tape) : Meter :=
  match code s with
  | 43 => ⟨false,3,2,0,0⟩
  | 104 => ⟨false,1,1,0,0⟩
  | 203 => ⟨false,1,0,0,0⟩
  | 302 => ⟨false,0,0,1,0⟩
  | 401 => ⟨false,0,1,1,0⟩
  | 430 => ⟨false,3,0,2,0⟩
  | 444 => ⟨false,4,3,2,0⟩
  | 1040 => ⟨false,1,0,1,0⟩
  | 1324 => ⟨false,1,0,0,0⟩
  | 2030 => ⟨false,1,0,0,0⟩
  | 2413 => ⟨false,1,0,0,0⟩
  | 3004 => ⟨false,0,2,0,3⟩
  | 3020 => ⟨false,0,1,0,0⟩
  | 3241 => ⟨false,0,1,0,0⟩
  | 3434 => ⟨true,0,2,3,3⟩
  | 4010 => ⟨false,0,1,1,0⟩
  | 4044 => ⟨false,0,2,3,3⟩
  | 4132 => ⟨false,0,0,1,0⟩
  | 4300 => ⟨false,3,2,0,0⟩
  | 4343 => ⟨true,3,2,0,5⟩
  | 4404 => ⟨false,3,2,0,4⟩
  | 4440 => ⟨false,4,2,3,0⟩
  | 10014 => ⟨false,1,1,0,0⟩
  | 10032 => ⟨false,0,0,1,0⟩
  | 10140 => ⟨false,1,0,1,0⟩
  | 10203 => ⟨false,1,0,0,0⟩
  | 10320 => ⟨false,0,1,0,0⟩
  | 10401 => ⟨false,0,1,1,0⟩
  | 20034 => ⟨false,0,2,3,3⟩
  | 20043 => ⟨false,3,2,0,4⟩
  | _ => ⟨false,0,0,0,0⟩

def accept (v : Node) :=
  let m := guess v.1
  enabled m v.2 && certificate m v.1

def path : Nat → Node → Bool
  | 0,v => accept v
  | n+1,v => accept v || path n (arc v.1 v.2)

def seeds (r : Digit) (q : Tape) : Tape → Bool
  | [] => true
  | c::w => (r != c || path 58 (q,w)) && seeds r q w

def profile (s : Tape) :=
  ([0,1,2,3,4] : Tape).all (fun r =>
    let a := arc s [r]
    seeds r a.1 a.2)

end Rule30.ForwardLoom.Bobbin.Fifo.Clone
