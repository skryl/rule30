import Rule30.ForwardStorage

/-!
An ordered pair of writes followed by a conditional increment.
The first written bit selects the destination in the following pair.
The carry out of this two-cell device can also serve as a borrow
along a word of arbitrary length.
-/
namespace Rule30.Twin.Dual.Borrow
open RingScan RingScan.Carry
open Storage (toggle select)

def invert (d : Pair) : Pair := ⟨!d.a,!d.b⟩
def first (h : Pair) := h.a && h.b
def interim (s : Bool) (d : Pair) := toggle s (invert d)

/-- Increment modulo four, low bit first, when the selector is clear. -/
def update (s : Bool) (d : Pair) : Pair := if s then d else ⟨!d.a,d.a ^^ d.b⟩

theorem paired (s : Bool) (d : Pair) :
    interim s d=toggle (!s) d ∧ toggle (!s) (interim s d)=d ∧
    select s (interim s d)=select s d := by
  cases s <;> simp [interim,toggle,invert,select]

theorem change (s : Bool) (d : Pair) :
    update s d= d ↔ s=true := by
  rcases d with ⟨a,b⟩
  cases a <;> cases b <;> cases s <;> decide

theorem distinguish (s : Bool) (d e : Pair) : update s d=update s e ↔ d=e := by
  rcases d with ⟨a,b⟩
  rcases e with ⟨x,y⟩
  cases a <;> cases b <;> cases x <;> cases y <;> cases s <;> decide

def number (d : Pair) := d.a.toNat + 2*d.b.toNat

theorem increment (s : Bool) (d : Pair) :
    number (update s d)=(number d + (!s).toNat)%4 := by
  rcases d with ⟨a,b⟩
  cases a <;> cases b <;> cases s <;> decide

/-- The fourth through seventh carries after the first three scans. -/
structure Four where
  a : Carry
  q : Triple
  deriving DecidableEq, Repr

def Four.step (c : Four) (b : Bool) : Four :=
  let v := c.a.next b
  ⟨v,joint c.q v.bit⟩

def walk (c : Four) (x : Tape) : Nat → Four
  | 0 => c
  | n+1 => (walk c x n).step (x n)

def root (s z : Bool) : Triple :=
  if s then ⟨cold,hot,hot⟩ else if z then ⟨hot,warm,hot⟩ else ⟨cold,cold,hot⟩

def head (h : Pair) : Tape := fun j =>
  if j=0 then h.a else if j=1 then h.b else decide (j=2)

def pre : Tape := fun j => (0x35ba65 : Nat).testBit j
def preOut (s : Bool) : Tape := fun j => (if s then 0x3e5e97 else 0xc05fa : Nat).testBit j
def lower (s : Bool) : Triple := if s then ⟨cold,cold,hot⟩ else ⟨cold,hot,cold⟩
def higher (s : Bool) : Four :=
  if s then ⟨cold,hot,hot,warm⟩ else ⟨cold,hot,cold,hot⟩

def raw (d : Pair) : Tape := fun j =>
  if j=0 then !d.a else if j=14 then !d.b else (0x28651406fc2ee4 : Nat).testBit j

def read (x : Tape) (i : Nat) : Pair := ⟨x i,x (i+14)⟩

def write (x : Tape) (i : Nat) (e : Pair) :=
  replace (replace x i e.a) (i+14) e.b

/-- Claimed third-scan contents, checked for every cell below. -/
def loaded (s : Bool) (d : Pair) (j : Nat) :=
  let z : Nat := match s,d.a,d.b with
    | false,false,false => 0x17fc6adb289818
    | false,false,true => 0x17fc6bffa2d818
    | false,true,false => 0x17fc6adb2897cd
    | false,true,true => 0x17fc6bffa2d7cd
    | true,false,false => 0x17fc6adc44017a
    | true,false,true => 0x17fc6c0019c17a
    | true,true,false => 0x17fc6adc44017b
    | true,true,true => 0x17fc6c0019c17b
  z.testBit j

theorem header (h : Pair) : Loop.walks empty (head h) 4=root (first h) true := by
  rcases h with ⟨a,b⟩
  cases a <;> cases b <;> decide

theorem align (s z : Bool) :
    let w := Loop.walks (root s z) pre
    w 22=lower s ∧ ∀ j : Fin 22,(w (j.val+1)).z.bit=preOut s j.val := by
  cases s <;> cases z <;> decide +kernel

set_option maxHeartbeats 3200000 in
theorem sync (s : Bool) (c : Four) : walk c (preOut s) 22=higher s := by
  rcases c with ⟨a,b,d,e⟩
  cases s <;> cases a <;> cases b <;> cases d <;> cases e <;> decide +kernel

set_option maxHeartbeats 2000000 in
theorem program (s : Bool) (d : Pair) :
    let w := Loop.walks (lower s) (raw d)
    w 54=⟨warm,hot,warm⟩ ∧
    (⟨(w 1).y.bit,(w 15).y.bit⟩ : Pair)=interim s d ∧ (w 3).y.bit=s ∧
    (∀ j : Fin 54,(w (j.val+1)).z.bit=loaded s d j.val) := by
  rcases d with ⟨a,b⟩
  cases s <;> cases a <;> cases b <;> decide +kernel

theorem values (s : Bool) (d : Pair) : read (loaded s d) 0=d ∧ loaded s d 1=s := by
  rcases d with ⟨a,b⟩
  cases s <;> cases a <;> cases b <;> decide

set_option maxHeartbeats 2400000 in
theorem reader (s : Bool) (d e : Pair) :
    let w := walk (higher s) (write (loaded s d) 0 e)
    (w 54).a=hot ∧
    ((w 54).q=root (select s e) false ∨ (w 54).q=root (select s e) true) ∧
    (⟨(w 1).q.y.bit,(w 15).q.y.bit⟩ : Pair)=update s e ∧
    (w 43).q.y.bit=select s e ∧ (w 54).q.y.bit=select s e := by
  rcases d with ⟨a,b⟩
  rcases e with ⟨x,y⟩
  cases s <;> cases a <;> cases b <;> cases x <;> cases y <;> decide +kernel

end Rule30.Twin.Dual.Borrow
