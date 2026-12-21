import Rule30.BobbinLogicReturnCyclerTwinStreamPolynomial

/-! What the decision addresses can observe. The complete bank is
retained, but this particular sequence of tests only reads its two
counts modulo five. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Stream.Parallel.Switch.Store
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxRecDepth 12000

def revise (b : Bool) (x y : Nat) := if b then (y,x+y) else (x+y,x)

theorem invertCount (v : Word) : tally (invert v)=((tally v).2,(tally v).1) := by
  induction v with
  | nil => rfl
  | cons i v ih =>
    change tally ((!i)::invert v)=_
    cases i <;> simp only [Bool.not_false,Bool.not_true,tally,ih]

theorem count (v : Word) (b : Bool) :
    tally (update v b)=revise b (tally v).1 (tally v).2 := by
  rw [update,run,run,tallyStep,invertCount]
  cases b <;> simp only [Stream.add,revise,if_true,Bool.false_eq_true,if_false,Nat.add_comm]

abbrev Residues := Digit × Digit

def shadow (v : Word) : Residues := (phase (tally v).1,phase (tally v).2)
def choose (a : Digit) (x : Residues) := x.1+x.2 != a
def move (b : Bool) (s : Residues) :=
  if b then (s.2,s.1+s.2) else (s.1+s.2,s.1)

theorem label (v : Word) (a : Digit) : bit a v=choose a (shadow v) := by
  rw [bit,Stream.size,Drift.phase_sum]
  rfl

theorem store (v : Word) (b : Bool) : shadow (update v b)=move b (shadow v) := by
  rw [shadow,count]
  cases b <;> simp only [move,shadow,revise,if_true,Bool.false_eq_true,if_false,Drift.phase_sum]

def transit (a : Digit) (s : Residues) := move (choose a s) s

def traceBits : Residues → Tape → Word
  | _,[] => []
  | s,a::l => choose a s :: traceBits (transit a s) l

theorem finite (v : Word) (l : Tape) : bits v l=traceBits (shadow v) l := by
  induction l generalizing v with
  | nil => rfl
  | cons a l ih => rw [bits,label,ih,store,traceBits,transit]

theorem sameBits (v w : Word) (h : shadow v=shadow w) (l : Tape) :
    bits v l=bits w l := by
  rw [finite,finite,h]

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Stream.Parallel.Switch.Store
