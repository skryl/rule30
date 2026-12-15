import Rule30.DoubleRelaySkipPlan

/-!
Five independent tag pins fit in a transparent six-digit header.
Each pin is calibrated against the earlier digits. Only the
sixth digit cancels their total parity.
-/
namespace Rule30.Two.Feedback.Five.Watch.Fold.Skip
open Wire (At Tape site)
open Frame (adjust)

abbrev Tag := Bool × Bool × Bool × Bool × Bool

def Task.tag : Task → Tag
  | .idle => (false,false,false,false,false)
  | .debit => (false,false,false,false,true)
  | .choose b => (false,false,false,true,b)
  | .pair b => (false,false,true,false,b)
  | .last => (false,false,true,true,false)
  | .finish => (false,false,true,true,true)
  | .close b c => (false,true,false,b,c)
  | .turn => (false,true,true,false,false)
  | .leave => (false,true,true,false,true)
  | .preDebit => (false,true,true,true,false)
  | .preCredit => (false,true,true,true,true)
  | .bias b => (true,false,false,false,b)
  | .exit e => (true,false,false,true,e)

def decode : Tag → Task
  | (false,false,false,false,false) => .idle
  | (false,false,false,false,true) => .debit
  | (false,false,false,true,b) => .choose b
  | (false,false,true,false,b) => .pair b
  | (false,false,true,true,false) => .last
  | (false,false,true,true,true) => .finish
  | (false,true,false,b,c) => .close b c
  | (false,true,true,false,false) => .turn
  | (false,true,true,false,true) => .leave
  | (false,true,true,true,false) => .preDebit
  | (false,true,true,true,true) => .preCredit
  | (true,false,false,false,b) => .bias b
  | (true,false,false,true,e) => .exit e
  | _ => .idle

def read (x : Row) (s : Int) : Tag := (x (s-18),x (s-40),x (s-62),x (s-84),x (s-106))

def raw (i j k l v : Bool) : Tape :=
  [Fixed.digit i,Fixed.digit j,Fixed.digit k,Fixed.digit l,Fixed.digit v,
    Fixed.digit (i ^^ j ^^ k ^^ l ^^ v)]

def tag (t : Tag) : Tape :=
  let i := adjust [] t.1
  let j := adjust [Fixed.digit i] t.2.1
  let k := adjust [Fixed.digit i,Fixed.digit j] t.2.2.1
  let l := adjust [Fixed.digit i,Fixed.digit j,Fixed.digit k] t.2.2.2.1
  let v := adjust [Fixed.digit i,Fixed.digit j,Fixed.digit k,Fixed.digit l] t.2.2.2.2
  raw i j k l v

theorem retract (u : Task) : decode u.tag=u := by cases u <;> rfl

theorem transparent (i j k l v : Bool) : Fixed.Clear (raw i j k l v) := by
  intro q
  cases i <;> cases j <;> cases k <;> cases l <;> cases v <;> cases q <;> rfl

theorem clear (t : Tag) : Fixed.Clear (tag t) := transparent _ _ _ _ _

variable {m : Nat} {x : Row} {q : Bool} {ds : Tape} {t : Tag}

theorem known (h : At m x (tag t++ds) q) : read x (site m (tag t++ds).length)=t := by
  let i := adjust [] t.1
  let j := adjust [Fixed.digit i] t.2.1
  let k := adjust [Fixed.digit i,Fixed.digit j] t.2.2.1
  let l := adjust [Fixed.digit i,Fixed.digit j,Fixed.digit k] t.2.2.2.1
  let v := adjust [Fixed.digit i,Fixed.digit j,Fixed.digit k,Fixed.digit l] t.2.2.2.2
  let f := Fixed.digit i
  let g := Fixed.digit j
  let u := Fixed.digit k
  let y := Fixed.digit l
  let w := Fixed.digit v
  let z := Fixed.digit (i ^^ j ^^ k ^^ l ^^ v)
  let s := site m (tag t++ds).length
  have a : x (s-18)=t.1 := Frame.adjusted (pre:=[]) (ds:=g::u::y::w::z::ds) h
  have b : x (s-40)=t.2.1 := Frame.adjusted (pre:=[f]) (ds:=u::y::w::z::ds) h
  have c : x (s-62)=t.2.2.1 := Frame.adjusted (pre:=[f,g]) (ds:=y::w::z::ds) h
  have d : x (s-84)=t.2.2.2.1 := Frame.adjusted (pre:=[f,g,u]) (ds:=w::z::ds) h
  have e : x (s-106)=t.2.2.2.2 := Frame.adjusted (pre:=[f,g,u,y]) (ds:=z::ds) h
  change read x s=t
  rw [read,a,b,c,d,e]

end Rule30.Two.Feedback.Five.Watch.Fold.Skip
