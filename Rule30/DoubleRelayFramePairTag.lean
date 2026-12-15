import Rule30.DoubleRelayFramePairCases

/-!
A fourth command pin distinguishes a prefix task from the regular
Fold code with identical first three pins. Two header digits flip
together, preserving the low bit and the 143-tick frame.
-/
namespace Rule30.Two.Feedback.Five.Watch.Fold.Pair
open Wire (At Tape site)
open Frame (Role adjust)

def Task.role : Task → Role
  | .idle => .debit false
  | .turn => .debit true
  | .leave => .credit false
  | .debit => .credit true
  | .bias false l => .bias l
  | .bias true false => .last
  | .bias true true => .judge

def task : Role → Task
  | .debit false => .idle
  | .debit true => .turn
  | .credit false => .leave
  | .credit true => .debit
  | .bias l => .bias false l
  | .last => .bias true false
  | .judge => .bias true true

def i (a : Bool) := adjust [] a
def j (a b : Bool) := adjust [Fixed.digit (i a)] b
def k (a b c : Bool) := adjust [Fixed.digit (i a),Fixed.digit (j a b)] c

def prefix3 (a b c : Bool) : Tape :=
  [Fixed.digit (i a),Fixed.digit (j a b),Fixed.digit (k a b c)]

def flip (z w : Bool) := if z then !w else w

def header (a b c z : Bool) : Tape :=
  prefix3 a b c++[Fixed.digit (flip z (k a b c)),Fixed.digit (flip z (j a b)),Fixed.digit (i a)]

def mark (r : Role) (z : Bool) := header r.code.1 r.code.2.1 r.code.2.2 z

def fourth (r : Role) :=
  let (a,b,c) := r.code
  k a b c ^^ Frame.mask (prefix3 a b c)

def special (x : Row) (s : Int) := x (s-84) ^^ fourth (Frame.read x s)

theorem retraction (u : Task) : task u.role=u := by
  cases u with
  | bias b l => cases b <;> cases l <;> rfl
  | _ => rfl

theorem ordinary (r : Role) : mark r false=r.tagged := rfl

theorem compensating (a b c z : Bool) :
    Fixed.Clear [Fixed.digit a,Fixed.digit b,Fixed.digit c,Fixed.digit (flip z c),
      Fixed.digit (flip z b),Fixed.digit a] := by
  intro q
  cases a <;> cases b <;> cases c <;> cases z <;> cases q <;> rfl

theorem clear (r : Role) (z : Bool) : Fixed.Clear (mark r z) := compensating _ _ _ _

variable {m : Nat} {x : Row} {q a b c z : Bool} {ds : Tape} {r : Role}

theorem seen (h : At m x (header a b c z++ds) q) :
    let s := site m (header a b c z++ds).length
    Frame.read x s=Frame.decode a b c ∧
    x (s-84)=((k a b c ^^ Frame.mask (prefix3 a b c)) ^^ z) := by
  let f := Fixed.digit (i a)
  let g := Fixed.digit (j a b)
  let v := Fixed.digit (k a b c)
  let y := Fixed.digit (flip z (k a b c))
  let w := Fixed.digit (flip z (j a b))
  have e := Frame.adjusted (pre:=[]) (a:=a) (ds:=g::v::y::w::f::ds) h
  have t := Frame.adjusted (pre:=[f]) (a:=b) (ds:=v::y::w::f::ds) h
  have d := Frame.adjusted (pre:=[f,g]) (a:=c) (ds:=y::w::f::ds) h
  have p := Frame.pin (pre:=prefix3 a b c) (b:=flip z (k a b c)) (ds:=w::f::ds) h
  rw [Frame.change] at p
  let s := site m (header a b c z++ds).length
  change x (s-18)=a at e
  change x (s-40)=b at t
  change x (s-62)=c at d
  change x (s-84)=_ at p
  change Frame.read x s=_ ∧ x (s-84)=_
  rw [Frame.read,e,t,d,p]
  cases z <;> simp [flip]

theorem identify (h : At m x (mark r z++ds) q) :
    let s := site m (mark r z++ds).length
    Frame.read x s=r ∧ special x s=z := by
  have v := seen (a:=r.code.1) (b:=r.code.2.1) (c:=r.code.2.2) (z:=z) h
  have e : Frame.decode r.code.1 r.code.2.1 r.code.2.2=r := by cases r <;> rfl
  dsimp only [mark,special]
  rw [v.1,e,v.2]
  change r=r ∧ ((fourth r ^^ z) ^^ fourth r)=z
  cases fourth r <;> cases z <;> exact ⟨rfl,rfl⟩

end Rule30.Two.Feedback.Five.Watch.Fold.Pair
