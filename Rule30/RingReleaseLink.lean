import Rule30.RingReleaseGate

/-! A 22-ray station with a writable operand and a programmable link.
The first scan emits (a AND b) XOR c on ray 13. The next scan
consumes that actual bit and the preceding station's result. Only
one copy of c is loaded. The common first zero of the eight gate
words makes the operand replaceable without editing its neighbors.
-/
namespace Rule30.RingRelease.Link
open RingScan Carry
set_option Elab.async false
set_option maxHeartbeats 1200000

/-- A symmetric truth table, indexed by the population of two bits. -/
structure Gate where
  zero : Bool
  one : Bool
  two : Bool
  deriving DecidableEq, Repr

def Gate.eval (g : Gate) (v m : Bool) :=
  if v && m then g.two else if v || m then g.one else g.zero

def Gate.word (g : Gate) : Word :=
  let z := g.zero
  let o := g.one
  let t := g.two
  match z, o, t with
  | false,false,false => [false,true,false,true,false,false,true,true]
  | true,false,false  => [false,false,false,true,false,false,true,true]
  | false,true,false  => [false,false,true,true,true,false,true,true]
  | true,true,false   => [false,true,true,true,false,false,true,true]
  | false,false,true  => [false,true,true,false,true,false,true,true]
  | true,false,true   => [false,false,true,false,false,false,true,true]
  | false,true,true   => [false,false,false,true,true,false,false,false]
  | true,true,true    => [false,true,false,true,true,false,false,false]

structure Slot where
  data : Inputs
  op : Gate
  deriving DecidableEq, Repr

def prepare (u : Inputs) : Word :=
  [!u.x,false,!u.x,!u.x,u.y,!u.y,u.y,!u.x,!u.y,u.x,!u.z,false,false]

def record (s : Slot) := prepare s.data ++ [true] ++ s.op.word

abbrev Pair := Carry × Carry

def advance (p : Pair) (b : Bool) : Pair :=
  let q := p.1.next b
  (q, p.2.next q.bit)

def walk (p : Pair) (w : Word) : Pair := w.foldl advance p

def inbox (v : Bool) : Pair := (cold,digit v)
def waiting (v m : Bool) : Pair := (digit (!m),digit v)
def stored (m : Bool) : Carry := if m then hot else warm
def supplied (v m r : Bool) : Pair := (stored m,(digit v).next r)

theorem gateWidth (g : Gate) : g.word.length=8 := by
  rcases g with ⟨a,b,c⟩;cases a <;> cases b <;> cases c <;> rfl

theorem size (s : Slot) : (record s).length=22 := by
  simp [record,gateWidth,prepare]

theorem compute (v : Bool) (u : Inputs) :
    walk (inbox v) (prepare u)=waiting v (product u) := by
  rcases u with ⟨a,b,c⟩;cases v <;> cases a <;> cases b <;> cases c <;> rfl

theorem write (m : Bool) : (digit (!m)).next true=stored m := by cases m <;> rfl

theorem value (m : Bool) : (stored m).bit=m := by cases m <;> rfl

theorem operate (g : Gate) (v m r : Bool) :
    walk (supplied v m r) g.word=inbox (g.eval v r) := by
  rcases g with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;> cases v <;> cases m <;> cases r <;> rfl

end Rule30.RingRelease.Link
