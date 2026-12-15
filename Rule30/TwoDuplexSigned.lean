import Rule30.TwoDuplexStream

/-!
A single bank can increment or decrement a natural operand on
demand. Flip its low bit in either case. A high-part change is
needed only when the input parity agrees with the command. In
that case the original low bit distinguishes carry from borrow.
The required representation of the high part is therefore fixed
by the operand alone.
-/
namespace Rule30.Two.Duplex.Signed
open Ruler
open Rotor.Front.Pair.Compass.DoubleTape.Direction.Cascade (last)

def odd (y : Nat) := decide (y%2=1)
def room (l y : Nat) := space (odd y) l (y/2)
def upper (y : Nat) (q : Bool) := q == odd y
def bad (y : Nat) (q : Bool) := !q && decide (y=0)
def move (y : Nat) (q : Bool) := if q then y+1 else y-1

def compute (b flag : Bool) (u : Nat) := if flag then 0 else 2*u+b.toNat

theorem arithmetic (y : Nat) (q : Bool) :
    let d := odd y
    let active := upper y q
    let f := failed d active (y/2)
    let high := write d active (y/2)
    f=bad y q ∧ compute (!d) f high=move y q := by
  by_cases h : y%2=1 <;> by_cases z : y=0 <;> cases q <;>
    simp [bad,compute,move,failed,write,upper,odd,h,z] <;> (try split) <;> omega

/-- The low output is always inverted. The raw carry command is
selected immediately above the high-part digits. -/
def parity (d : Bool) : Gate := ⟨!d,d,!d,!d⟩
def tape (l y : Nat) :=
  (parity (odd y)).word :: bank (cells (odd y) l (y/2))

def read (x : Row) (j : Int) (l : Nat) :=
  let b := report x j
  compute b (rejected x j l) (response (!b) x j l)

def raw (x : Row) (j : Int) (l : Nat) :=
  let d := x (j-15)
  d.toNat + 2*before d x j l

variable {x : Row} {j : Int} {l y : Nat} {q : Bool}

theorem low (h : Ready x j (tape l y)) (u : x (j+1)=true) (b : x j=q) :
    x (j-15)=odd y ∧ report x j=(!odd y) ∧ command x j=upper y q ∧
    frame x 8 (j-16+1)=true ∧
    Ready (frame x 8) (j-16) (bank (cells (odd y) l (y/2))) := by
  obtain ⟨a,t⟩ := Ready.gate (g:=parity (odd y)) h u
  obtain ⟨d,f,e⟩ := a.run
  rw [b,show (parity (odd y)).next q=upper y q by
    unfold upper;cases odd y <;> cases q <;> rfl] at f
  rw [show (parity (odd y)).emit (x j)=(!odd y) by cases x j <;> rfl] at d
  exact ⟨a.raw.2.1,d,f,by rwa [show j-16+1=j-15 by omega],t⟩

def Done (r : Row) (i : Int) (l y : Nat) (q : Bool) :=
  raw r i l=y ∧ report r i=(!odd y) ∧ command r i=upper y q ∧
  rejected r i l=bad y q ∧ read r i l=move y q ∧
  frame (frame r 8) (8*l) (i-16-16*l+1)=true

theorem signed (s : room l y) (h : Ready x j (tape l y)) (u : x (j+1)=true) (b : x j=q) :
    Done x j l y q := by
  obtain ⟨a,d,t,e,r⟩ := low h u b
  have z : Ready (frame x 8) (j-16) (bank (cells (odd y) l (y/2)) ++ []) := by
    rwa [List.append_nil]
  obtain ⟨i,f,w,_,g⟩ := splitBank (credit:=odd y) (n:=y/2) (k:=l) s z e (active:=upper y q) t
  obtain ⟨k,c⟩ := arithmetic y q
  refine ⟨?_,d,t,f.trans k,?_,g⟩
  · rw [raw,a,before,i]
    by_cases m : y%2=1 <;> simp [odd,m] <;> omega
  rw [read,d,Bool.not_not,rejected,f,response,w]
  exact c

theorem enough (y : Nat) : ∃ l, room l y := by
  obtain ⟨_,l,_,e⟩ := Duplex.enough 0 (y/2)
  exact ⟨l,e (odd y)⟩

end Rule30.Two.Duplex.Signed
