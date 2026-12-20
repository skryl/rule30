import Rule30.LampStopBorrowSignedArithmetic
import Rule30.GridRevisitPhaseForkWakeSubtractMask

/-!
Seventeen digits suffice for any two settings, one for each value
of the generated control. The proof allows all states
of the seven pairs to the east of the control. The same operand
immediately follows in both cases.
-/
namespace Rule30.LampStop.Borrow.Signed
open Diagonal (Digit)
open Diagonal.Packets (readAt)
open Triple (trim line advance process follow trimmed route partial_line)
open Grid.Revisit.PhaseCounter.Fork.Wake.Subtract.Delay
open Command (Op gate)
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 4600

abbrev Setting := Fin 4
def direction (a : Setting) := a.val.testBit 1
def enabled (a : Setting) := a.val.testBit 0
def choose (a b : Setting) (c : Bool) := if c then b else a

def reset (a b : Setting) : List Digit := List.map Triple.digit <|
  match a.val,b.val with
  | 0,0 => [0,0,0,0,0,0,0,1,2,1,2,1,2,3,0,1,3]
  | 0,1 => [0,0,0,0,3,0,1,0,3,2,2,1,3,0,3,2,3]
  | 0,2 => [0,0,0,0,0,0,3,3,0,3,0,1,2,3,0,1,3]
  | 0,3 => [0,0,0,0,0,3,0,0,3,0,2,0,3,1,2,2,3]
  | 1,0 => [0,0,0,0,3,0,1,0,3,2,1,3,0,0,3,2,3]
  | 1,1 => [0,0,0,0,0,1,2,1,2,1,2,1,0,1,0,3,0]
  | 1,2 => [0,0,0,0,3,0,3,0,2,2,3,1,2,3,0,1,3]
  | 1,3 => [3,0,3,3,0,3,0,3,0,1,3,1,3,1,2,2,3]
  | 2,0 => [0,0,0,0,0,3,3,3,0,3,0,1,2,3,0,1,3]
  | 2,1 => [0,0,0,0,3,0,3,0,1,2,3,1,2,3,0,1,3]
  | 2,2 => [0,0,0,0,0,0,1,2,1,2,1,2,3,0,0,1,3]
  | 2,3 => [0,0,0,3,0,3,3,0,0,0,1,1,2,0,3,1,3]
  | 3,0 => [0,0,0,0,3,0,3,0,1,0,0,3,1,0,2,2,3]
  | 3,1 => [0,0,3,3,0,3,0,3,0,1,3,1,3,1,2,2,3]
  | 3,2 => [0,0,0,0,3,3,3,0,3,0,1,1,2,0,3,1,3]
  | _,_ => [0,0,0,0,0,1,1,2,1,2,1,2,3,2,1,0,3]

@[simp] theorem reset_length (a b : Setting) : (reset a b).length=17 := by
  revert a b
  decide +kernel

def initial (c : Bool) := Mask.bit (false,c)::List.replicate 7 (15:Mask.Set)

def check (a b : Setting) (c : Bool) :=
  let z := Mask.after (initial c) (reset a b)
  let d := choose a b c
  z.all Mask.sole && decide (z.map Mask.toDigit=key (direction d) (enabled d))

theorem works : ∀a b c,check a b c=true := by decide +kernel

theorem arm {x : Row} {j : Int} {c : Bool} {a b : Setting} {w : List Bool} {v : List Digit}
    (p : Port x j c (reset a b ++ (program w ++ v))) :
    let d := choose a b c
    Ready x j 17 (direction d) (enabled d) w v := by
  have f : Mask.Covers (initial c) (line x j 0 8) := by
    rw [line,p.live]
    exact ⟨Mask.single _,Mask.unconstrained _ _ _ _⟩
  obtain ⟨e,r⟩ := follow (n:=8) (reset a b) _ p.data
  rw [Nat.zero_add,reset_length] at e r
  have q := works a b c
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at q
  exact ⟨r,by rw [e,(f.after _).trim q.1,q.2]⟩

end Rule30.LampStop.Borrow.Signed
