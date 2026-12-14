import Rule30.RingTime

/-!
A single pair of raw operands. The second address is overwritten by
XOR and then equality. A second copy appears farther along the same
packet. All three passes act on the same right-moving rays.
-/
namespace Rule30.Twin
open RingScan RingScan.Carry

structure Op where
  a : Bool
  b : Bool
  neg : Bool
  deriving DecidableEq, Repr

def Op.diff (p : Op) := p.a ^^ p.b

def code (p : Op) : Nat → Bool
  | 0 => p.a
  | 7 => p.b
  | 30 => p.neg
  | 1 | 5 | 6 | 10 | 11 | 12 | 14 | 15 | 16 | 17 | 18 | 19 | 21 | 23 | 24
  | 26 | 27 | 31 | 32 | 33 | 36 | 38 | 39 | 40 => true
  | _ => false

def header (v : Bool) : Nat → Bool
  | 0 | 4 => true
  | 2 => v
  | _ => false

structure Mask where
  first : Bool
  copy : Bool
  second : Bool
  next : Bool
  deriving DecidableEq, Repr

def patch (i : Nat) (h e x : Bool) := if i=7 then h else if i=20 then e else x
def later (i : Nat) (m d x : Bool) := if i=7 then m else if i=26 then d else x

def effective (p : Op) (t : Mask) (v : Bool) :=
  if p.diff then
    if t.first then (if t.second then (!p.a || v) else !v) else true
  else v ^^ t.second

def main (p : Op) (t : Mask) (v : Bool) := effective p t v || !t.next
def result (p : Op) (t : Mask) (v : Bool) := main p t v ^^ p.neg

structure Triple where
  x : Carry
  y : Carry
  z : Carry
  deriving DecidableEq, Repr

def empty : Triple := ⟨cold,cold,cold⟩
def ready (v : Bool) : Triple := ⟨hot,cold,if v then hot else cold⟩


def joint (q : Triple) (a : Bool) : Triple :=
  let u := q.x.next a
  let w := q.y.next u.bit
  ⟨u,w,q.z.next w.bit⟩

def cross (q : Triple) (i : Nat) (a : Bool) (t : Mask) : Triple :=
  let u := q.x.next a
  let w := q.y.next (patch i t.first t.copy u.bit)
  ⟨u,w,q.z.next (later i t.second t.next w.bit)⟩

def lead (v : Bool) : Nat → Triple
  | 0 => empty
  | i+1 => joint (lead v i) (header v i)

def read (p : Op) (t : Mask) (v : Bool) : Nat → Triple
  | 0 => ready v
  | i+1 => cross (read p t v i) i (code p i) t

def link (g s : Bool) : Triple :=
  ⟨if g then hot else cold,if g then warm else hot,
    if s then (if g then hot else warm) else cold⟩

def mid (g e d s : Bool) : Nat → Triple
  | 0 => link g s
  | i+1 => cross (mid g e d s i) (20+i) (code ⟨false,false,false⟩ (20+i))
      ⟨false,e,false,d⟩

def finish (c s : Bool) : Nat → Triple
  | 0 => ready s
  | i+1 => joint (finish c s i) (code ⟨false,false,c⟩ (30+i))

theorem leading (v : Bool) : lead v 7=ready v := by cases v <;> decide

theorem raw (p : Op) : code p 0=p.a ∧ code p 7=p.b ∧ code p 30=p.neg :=
  ⟨rfl,rfl,rfl⟩

theorem visible (v : Bool) : (ready v).z.bit=v := by cases v <;> rfl

theorem bridge (g s : Bool) : (link g s).x.bit=g := by cases g <;> rfl

end Rule30.Twin
