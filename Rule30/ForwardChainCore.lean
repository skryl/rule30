import Rule30.DualBlock

/-!
A single bit selects one of two old gates. A packet stores two literal
pairs. One computes NAND and the other computes OR. The previous result
selects the answer and the answer drives the next choice. This file
checks the five scan states required by the local circuit.
-/
namespace Rule30.Twin.Dual.Chain
open RingScan RingScan.Carry

structure Cell where
  yes : Pair
  no : Pair
  deriving DecidableEq, Repr

def Cell.left (d : Cell) := !(d.yes.a && d.yes.b)
def Cell.right (d : Cell) := d.no.a || d.no.b
def Cell.eval (d : Cell) (s : Bool) := if s then d.left else d.right

def data (d : Cell) (j : Nat) := match j with
  | 0 => d.yes.a
  | 6 => d.yes.b
  | 30 => d.no.a
  | 33 => d.no.b
  | _ => (0x300a04181020480 : Nat).testBit j

def head (d : Cell) := put (data d) 59 (fun i => (0x322 : Nat).testBit i)

def ender (i : Nat) := (0x681c : Nat).testBit i

def marker (s : Bool) (i : Nat) := (if s then (0x32 : Nat) else 0x19).testBit i

/-- A packet can delay a handoff through an arbitrary number of
three-ray groups. The number of groups is a property of the packet. -/
def stride (g : Nat) := 89+3*g

def code (d : Cell) (g : Nat) := put (head d) 71 (put dark (1+3*g) ender)

def read (x : Tape) (i : Nat) : Cell :=
  ⟨⟨x i,x (i+6)⟩,⟨x (i+30),x (i+33)⟩⟩

structure Five where
  x : Carry
  y : Carry
  z : Carry
  w : Carry
  u : Carry
  deriving DecidableEq, Repr

def Five.next (q : Five) (b : Bool) : Five :=
  let a := q.x.next b
  let c := q.y.next a.bit
  let d := q.z.next c.bit
  let e := q.w.next d.bit
  ⟨a,c,d,e,q.u.next e.bit⟩

def walk (q : Five) (x : Tape) : Nat → Five
  | 0 => q
  | i+1 => (walk q x i).next (x i)

def phase (s : Bool) := if s then warm else cold

def level (s : Bool) := if s then hot else cold

def enter (s : Bool) (u : Carry) : Five := ⟨cold,cold,hot,phase s,u⟩

def wire (s : Bool) (u : Carry) : Five := ⟨cold,cold,cold,level s,u⟩

def sent (s : Bool) : Five := ⟨cold,cold,cold,hot,phase s⟩

theorem boot (s : Bool) :
    ∃ u,walk ⟨cold,cold,cold,cold,cold⟩ (marker s) 6=enter s u := by
  cases s <;> first | exact ⟨cold,by decide⟩ | exact ⟨warm,by decide⟩ | exact ⟨hot,by decide⟩

set_option maxHeartbeats 1600000 in
theorem circuit (d : Cell) (s : Bool) (u : Carry) :
    let f := walk (enter s u) (head d)
    (f 9).x.bit=d.left ∧ (f 35).x.bit=d.right ∧ (f 5).w.bit=s ∧
    (f 58).w.bit=d.eval s ∧ f 71=wire (d.eval s) cold := by
  rcases d with ⟨⟨a,b⟩,⟨c,e⟩⟩
  cases a <;> cases b <;> cases c <;> cases e <;> cases s <;> cases u <;> decide +kernel

theorem travel (s v : Bool) :
    walk (wire s (level v)) dark 3=wire s (level v) := by
  cases s <;> cases v <;> decide

theorem route (s v : Bool) :
    walk (wire s (level v)) ender 17=sent v := by
  cases s <;> cases v <;> decide +kernel

end Rule30.Twin.Dual.Chain
