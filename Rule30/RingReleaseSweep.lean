import Rule30.RingReleaseLinkEdit

/-!
An extensible version of the linked gates. Each record receives a
fresh AND operand in the first scan. Its two input fields and its
gate can be separated by arbitrarily long runs of zeros. These gaps
keep data and program independent when delaying a future release.
-/
namespace Rule30.RingRelease.Sweep
open RingScan Carry
open Link (Pair walk inbox waiting supplied)
set_option Elab.async false
set_option maxHeartbeats 1500000

structure Op where
  x : Bool
  y : Bool
  gate : Link.Gate
  deriving DecidableEq, Repr

def Op.bit (s : Op) := s.x && s.y
def first (x : Bool) : Word := [!x,false,false]
def second (y : Bool) : Word :=
  [false,false,!y,false,false,!y,false,false,false]
def gap (d : Nat) := List.replicate (3*d) false
def lead (d : Nat) (s : Op) := first s.x ++ gap d ++ second s.y ++ gap d
def raw (d : Nat) (s : Op) := lead d s ++ [true] ++ s.gate.word
def tap (d : Nat) := 12+6*d
def count (d : Nat) := tap d+9

theorem lead_length (d : Nat) (s : Op) : (lead d s).length=tap d := by
  simp [lead,first,second,gap,tap];omega

theorem raw_length (d : Nat) (s : Op) : (raw d s).length=count d := by
  simp [raw,lead_length,Link.gateWidth,count]

theorem rest (v b : Bool) (d : Nat) :
    walk (waiting v b) (gap d)=waiting v b := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have r : Link.advance (Link.advance (Link.advance (waiting v b) false) false) false=
        waiting v b := by cases v <;> cases b <;> rfl
    rw [gap,Nat.mul_succ,List.replicate_succ,List.replicate_succ,List.replicate_succ,
      Link.walk,List.foldl_cons,List.foldl_cons,List.foldl_cons,r]
    exact ih

theorem leading (d : Nat) (s : Op) (v : Bool) :
    walk (inbox v) (lead d s)=waiting v s.bit := by
  have a : walk (inbox v) (first s.x)=waiting v s.x := by
    cases v <;> cases s.x <;> rfl
  have b : walk (waiting v s.x) (second s.y)=waiting v s.bit := by
    unfold Op.bit;cases v <;> cases s.x <;> cases s.y <;> rfl
  have j (x y : Word) (p : Pair) : walk p (x++y)=walk (walk p x) y := List.foldl_append
  rw [lead,j,j,j,a,rest,b,rest]

theorem word (d : Nat) (s : Op) (v : Bool) :
    walk (inbox v) (raw d s)=inbox (s.gate.eval v s.bit) := by
  have j (x y : Word) (p : Pair) : walk p (x++y)=walk (walk p x) y := List.foldl_append
  have l : walk (waiting v s.bit) [true]=supplied v s.bit s.bit := by
    cases s.bit <;> rfl
  rw [raw,j,j,leading,l,Link.operate]

end Rule30.RingRelease.Sweep
