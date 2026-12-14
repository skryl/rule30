import Rule30.DualBlock

/-!
A pair of independently loaded cells. A first double scan toggles
one cell. A second double scan reads just the toggled cell, even
when either or both cells are changed between the two scans.
-/
namespace Rule30.Twin.Dual.Storage
open RingScan RingScan.Carry

def select (s : Bool) (d : Pair) := if s then d.b else d.a

def toggle (s : Bool) (d : Pair) : Pair :=
  if s then ⟨d.a,!d.b⟩ else ⟨!d.a,d.b⟩

def first (h : Pair) := !(h.a && h.b)

def input (h : Pair) (j : Nat) :=
  if j=1 then h.a else if j=4 then h.b else (0x1a9 : Nat).testBit j

def raw (d : Pair) (j : Nat) :=
  if j=7 then d.a else if j=29 then d.b else (0x320425890721a : Nat).testBit j

def read (x : Tape) (i : Nat) : Pair := ⟨x (i+7),x (i+29)⟩

def write (x : Tape) (i : Nat) (d : Pair) :=
  replace (replace x (i+7) d.a) (i+29) d.b

def twice (x : Tape) := passes x 2

structure Two where
  a : Carry
  b : Carry
  deriving DecidableEq, Repr

def inlet (s : Bool) : Two := ⟨cold,if s then hot else cold⟩

def Two.step (q : Two) (b : Bool) : Two :=
  let u := q.a.next b
  ⟨u,q.b.next u.bit⟩

def walk (q : Two) (x : Tape) : Nat → Two
  | 0 => q
  | n+1 => (walk q x n).step (x n)

/-- The entire updated record, checked below against the first two scans. -/
def stored (s : Bool) (d : Pair) (j : Nat) :=
  let z : Nat := match s,d.a,d.b with
    | false,false,false => 0x3264411939fa
    | false,false,true => 0x3264611939fa
    | false,true,false => 0x32644119347a
    | false,true,true => 0x32646119347a
    | true,false,false => 0x32533ca24201
    | true,false,true => 0x32645ca24201
    | true,true,false => 0x32533ca24281
    | true,true,true => 0x32645ca24281
  z.testBit j

theorem header (h : Pair) : walk (inlet false) (input h) 9=inlet (first h) := by
  rcases h with ⟨a,b⟩
  cases a <;> cases b <;> decide

set_option maxHeartbeats 1800000 in
theorem program (s : Bool) (d : Pair) :
    let w := walk (inlet s) (raw d)
    w 50=inlet false ∧ (w 8).a.bit=d.a ∧ (w 30).a.bit=d.b ∧
    (∀ j : Fin 50,(w (j.val+1)).b.bit=stored s d j.val) := by
  rcases d with ⟨a,b⟩
  cases s <;> cases a <;> cases b <;> decide +kernel

theorem remembered (s : Bool) (d : Pair) :
    read (stored s d) 0=toggle s d ∧ stored s d 0=s ∧ stored s d 49=false := by
  rcases d with ⟨a,b⟩
  cases s <;> cases a <;> cases b <;> decide

set_option maxHeartbeats 3200000 in
theorem reader (s : Bool) (d e : Pair) (q : Two) :
    let w := walk q (write (stored s d) 0 e)
    w 50=inlet (select s e) ∧ (w 39).b.bit=select s e := by
  rcases d with ⟨a,b⟩
  rcases e with ⟨u,v⟩
  rcases q with ⟨m,n⟩
  cases s <;> cases a <;> cases b <;> cases u <;> cases v <;>
    cases m <;> cases n <;> decide +kernel

theorem other (s : Bool) (d : Pair) :
    select s (toggle s d)=(!select s d) ∧ select (!s) (toggle s d)=select (!s) d := by
  cases s <;> exact ⟨rfl,rfl⟩

theorem newly (s : Bool) (d : Pair) : toggle s (toggle s d)=d := by
  cases s <;> simp [toggle]

theorem branches (d : Pair) :
    (toggle false d).a≠(toggle true d).a ∧ (toggle false d).b≠(toggle true d).b := by
  simp [toggle]

end Rule30.Twin.Dual.Storage
