import Rule30.BobbinLogicReturnWingsHalf
import Rule30.BobbinLogicReturnCutBoolean

/-! A final half exchange puts the registers in the order needed for
readout. At cursor one, every counter cell becomes a two or a three.
The threes erase in the next sweep. The twos become threes and erase
one sweep later. Their two shifts give 25 distinct addresses. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Wings.Tap
open Drift (Sends)
open Action (act rep)
open Cut.Sensor (fast fast_eq)
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 3500000

def born (w : Tape) := (Exact.sendFast 1 w).ones
def p := born C
def s := born (D ++ A)
def t := born B

def fields (m n : Nat) :=
  p ++ Reel.ticks 2 m ++ s ++ Reel.ticks 3 n ++ t

theorem first (m n : Nat) : Sends [1] (right m ++ left n) [1] (fields m n) := by
  have a : Sends [1] C [1] p := by apply Reel.sound;decide +kernel
  have b : Sends [1] (D ++ A) [1] s := by apply Reel.sound;decide +kernel
  have c : Sends [1] B [1] t := by apply Reel.sound;decide +kernel
  have d : Sends [1] [2] [1] [2] := ⟨rfl,rfl⟩
  have e : Sends [1] [1] [1] [3] := ⟨rfl,rfl⟩
  have g := (((a.join (Reel.copies d m)).join b).join (Reel.copies e n)).join c
  simpa only [right,left,fields,List.append_assoc] using g

theorem load (k m n : Nat) :
    Sends (rep H k ++ up ++ [1]) (registers m n) (rep H k ++ up ++ [1])
      (fields (m+3*k+3) (n+3*k)) := by
  have g := iterate m n k
  rw [fresh (m+3*k) (n+3*k)] at g
  exact (g.thenRun (exchange _ _)).thenRun (first _ _)

theorem invisible3 (l : Tape) : act (Reel.ticks 3 5) l=l := by
  cases l with
  | nil => rfl
  | cons y l =>
    have e : send y (Reel.ticks 3 5)=⟨y,[]⟩ := by decide +revert +kernel
    rw [act,e];exact congrArg (List.cons y) (Action.none l)

theorem invisible2 (l : Tape) : act (Reel.ticks 2 5) (2::l)=2::l := by
  rw [act,show send 2 (Reel.ticks 2 5)=⟨2,Reel.ticks 3 5⟩ by decide +kernel]
  exact congrArg (List.cons 2) (invisible3 l)

def trace (a q : Digit) : Tape := [3,a,q]

theorem leftStep (m n : Nat) (a q : Digit) :
    act (fields (m+5) n) (trace a q)=act (fields m n) (trace a q) := by
  have e : (send 3 p).write=2 := by decide +kernel
  rw [fields,fields,show m+5=5+m from Nat.add_comm _ _,Reel.ticks_add]
  simp only [Action.append]
  rw [trace,act,e,invisible2]

theorem rightStep (m n : Nat) (a q : Digit) :
    act (fields m (n+5)) (trace a q)=act (fields m n) (trace a q) := by
  simp only [fields,Reel.ticks_add,Action.append,invisible3]

theorem reduced (m n : Nat) (a q : Digit) :
    act (fields m n) (trace a q)=act (fields (m%5) (n%5)) (trace a q) := by
  have h (x y : Nat) :
      act (fields (m%5+5*x) (n%5+5*y)) (trace a q) =
        act (fields (m%5) (n%5)) (trace a q) := by
    induction x with
    | zero =>
      induction y with
      | zero => rfl
      | succ y ih => rw [Nat.mul_succ,←Nat.add_assoc,rightStep];exact ih
    | succ x ih => rw [Nat.mul_succ,←Nat.add_assoc,leftStep];exact ih
  simpa only [Nat.mod_add_div] using h (m/5) (n/5)

def secondDigit (a : Digit) := a-1
def bias (n : Digit) : Digit := if n.val<2 then 3 else 4
def firstDigit (a q : Digit) := q-bias (secondDigit a)
def tailPhase (a q : Digit) :=
  (fast (fields (firstDigit a q).val (secondDigit a).val) (trace a q))[2]!

theorem finite (a q : Digit) :
    act (fields (firstDigit a q).val (secondDigit a).val) (trace a q)=
      [a,q,tailPhase a q] := by
  rw [←fast_eq]
  decide +revert +kernel

theorem decode (m n : Nat) :
    ∃a q,firstDigit a q=phase m ∧ secondDigit a=phase n ∧
      act (fields m n) (trace a q)=[a,q,tailPhase a q] := by
  have e : ∀x y : Digit,∃a q,firstDigit a q=x ∧ secondDigit a=y := by
    intro x y
    exact ⟨y+1,x+bias y,
      (show ∀x y : Digit,firstDigit (y+1) (x+bias y)=x by decide) x y,
      (show ∀y : Digit,secondDigit (y+1)=y by decide) y⟩
  obtain ⟨a,q,h,g⟩ := e (phase m) (phase n)
  refine ⟨a,q,h,g,?_⟩
  have b := finite a q
  rw [h,g] at b
  rw [reduced]
  exact b

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Wings.Tap
