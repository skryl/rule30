import Rule30.CompassGrowthCounterTableHeader

/-!
An observer for every finite instruction table. The selected register
is a unary marker distance. The other register is the remainder of
the decoded extent. Direction is fixed by the decoded label.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table
open Ruler (frame)
open Two (Config Instr)

abbrev Label (k : Nat) := Fin (k+1)
abbrev Program (k : Nat) := Label k → Instr (Label k)
abbrev State (k : Nat) := Config (Label k)

variable {k : Nat} (p : Program k)

def useY : Instr (Label k) → Bool
  | .incY _ | .decY _ _ => true
  | _ => false

def branch : Instr (Label k) → Bool
  | .decX .. | .decY .. => true
  | _ => false

def amount (c : State k) := if useY (p c.pc) then c.y else c.x
def total (c : State k) := c.x+c.y

def registers (q : Label k) (m a : Nat) : State k :=
  if useY (p q) then ⟨q,m-a,a⟩ else ⟨q,a,m-a⟩

theorem bounds (c : State k) : amount p c≤total c := by
  unfold amount total
  split <;> omega

theorem unpacked (c : State k) :
    registers p c.pc (total c) (amount p c)=c := by
  rcases c with ⟨q,x,y⟩
  simp only [registers,total,amount]
  split <;> simp_all <;> omega

/-- The instruction table routes the observed bit. For DECJZ
a high bit is zero. For INC the bit is the amount transferred
by the physical write. Subtraction saturates on an edited input. -/
def update (c : State k) (bit : Bool) : State k :=
  match p c.pc with
  | .incX q => ⟨q,c.x+bit.toNat,c.y⟩
  | .incY q => ⟨q,c.x,c.y+bit.toNat⟩
  | .decX q r => if bit then ⟨r,c.x,c.y⟩ else ⟨q,c.x-1,c.y⟩
  | .decY q r => if bit then ⟨r,c.x,c.y⟩ else ⟨q,c.x,c.y-1⟩
  | .halt => c

def expected (c : State k) :=
  if branch (p c.pc) then decide (amount p c=0) else true

theorem actual (c : State k) : update p c (expected p c)=Two.step p c := by
  cases a : p c.pc <;> simp [update,expected,amount,branch,useY,Two.step,a]

theorem choices (c : State k) :
    match p c.pc with
    | .incX q => update p c false=⟨q,c.x,c.y⟩ ∧ update p c true=⟨q,c.x+1,c.y⟩
    | .incY q => update p c false=⟨q,c.x,c.y⟩ ∧ update p c true=⟨q,c.x,c.y+1⟩
    | .decX q r => update p c false=⟨q,c.x-1,c.y⟩ ∧ update p c true=⟨r,c.x,c.y⟩
    | .decY q r => update p c false=⟨q,c.x,c.y-1⟩ ∧ update p c true=⟨r,c.x,c.y⟩
    | .halt => update p c false=c ∧ update p c true=c := by
  cases a : p c.pc <;> simp [update,a]

/-- A moving snapshot with an upper bound on its occupied width.
The bound may be any larger number. The rightmost possible ray is 0. -/
structure Window where
  data : Row
  bound : Nat

def Window.width (w : Window) := measure w.data w.bound
def Window.field (w : Window) (k : Nat) := header k w.width

def Header.pc (a : Header) (k : Nat) : Label k :=
  ⟨a.label%(k+1),Nat.mod_lt _ (Nat.succ_pos _)⟩

def gap (z : Row) (a : Header) :=
  Odometer.first (fun j => z (a.ray+1+↑j)) a.distance

def read (w : Window) :=
  let a := w.field k
  registers p (a.pc k) a.total (gap w.data a/2)

def Header.tip (a : Header) (k width : Nat) : Int :=
  let b := radix k a.prior a.total
  (-(width:Int)+2*↑(b*pack b a.label a.total a.distance))

def locatePort (width : Nat) :=
  let a := header k width
  if branch (p (a.pc k)) then a.ray else a.tip k width-1

def output (w : Window) := locatePort p w.width

def signal (w : Window) := frame w.data 1 (output p w)

def stop (w : Window) :=
  match p (w.field k |>.pc k) with
  | .halt => signal p w
  | _ => false

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table
