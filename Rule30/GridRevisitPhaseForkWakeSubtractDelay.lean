import Rule30.GridRevisitPhaseForkWakeSubtractForever
import Rule30.TrackSpoolQuotientDelayFlow

/-!
A finite operand can be prepared independently of how many complete
idle periods will elapse. The 68-tick clock acts on every width n
western strip by a unitriangular map. Repeating the clock 2^n times
restores the entire strip. A direct inverse prepares the desired
word at the first command date without evaluating any later command.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Subtract.Delay
open HiddenFollow.Phase
open Ruler (frame)
open Arithmetic (Tape Signal Transform Unitriangular Agree act drive iterate)
open TrackSpool.Quotient.Delay
open LampStop.Octave.Half.Band (Clock Idle)
open Loop (port due)
set_option maxHeartbeats 2000000

def input (clock : Clock) (t : Nat) : Signal :=
  ((clock t).testBit 0,(clock t).testBit 1)
def flow (clock : Clock) : Nat → Transform
  | 0 => id
  | t+1 => fun u => act (input clock t) (flow clock t u)
def undo (s : Signal) (v : Tape) : Tape
  | 0 => v 0 ^^ (s.1 || s.2)
  | 1 => v 1 ^^ (undo s v 0 || s.1)
  | i+2 => v (i+2) ^^ (undo s v (i+1) || undo s v i)
def rewind (clock : Clock) : Nat → Transform
  | 0 => id
  | t+1 => fun v => rewind clock t (undo (input clock t) v)
def idleClock (t : Nat) := Table.clock (603+t)

variable {x : Row} {j : Int} {t n m : Nat} {c : Clock}

theorem law (clock : Clock) (t : Nat) : Unitriangular (flow clock t) := by
  induction t with
  | zero => exact fun _ _ _ _ => rfl
  | succ t ih => exact ih.comp (Arithmetic.control _)

theorem inverse (s : Signal) (v : Tape) : act s (undo s v)=v := by
  funext i
  rw [act]
  match i with
  | 0 => simp only [drive,undo,Bool.xor_assoc,Bool.xor_self,Bool.xor_false]
  | 1 => simp only [drive,undo,Bool.xor_assoc,Bool.xor_self,Bool.xor_false]
  | i+2 => simp only [drive,undo,Bool.xor_assoc,Bool.xor_self,Bool.xor_false]

theorem recover (clock : Clock) (t : Nat) (v : Tape) :
    flow clock t (rewind clock t v)=v := by
  induction t generalizing v with
  | zero => rfl
  | succ t ih => simp only [rewind,flow,ih,inverse]

theorem physical (h : Idle c x j t) :
    Time.west (frame x t) j=flow c t (Time.west x j) := by
  induction t with
  | zero => rw [Ruler.origin];rfl
  | succ t ih =>
    obtain ⟨q,g,a⟩ := (h t (by omega)).small
    have u := g 0 (by decide)
    have v := g 1 (by decide)
    simp only [Int.natCast_zero,Int.add_zero,Int.natCast_one] at u v
    have e : (input c t).1=frame x t j ∧
        ((input c t).1 || (input c t).2)=(frame x t j || frame x t (j+1)) := by
      simp only [input,←a,u,v]
      exact (by decide : ∀q : Fin 4, (eff q.val).testBit 0=q.val.testBit 0 ∧
        ((eff q.val).testBit 0 || (eff q.val).testBit 1)=(q.val.testBit 0 || q.val.testBit 1)) q
    simp only [flow,←ih (fun r s=>h r (by omega))]
    funext i
    rw [Time.west,HiddenTile.advance,localRule,act]
    congr 1
    match i with
    | 0 => rw [drive,e.2];congr 2 <;> omega
    | 1 => rw [drive,e.1,Time.west];congr 2 <;> omega
    | i+2 => rw [drive,Time.west,Time.west];congr 2 <;> omega

theorem arrive {v : Tape} (h : Idle c x j t)
    (z : Agree n (Time.west x j) (rewind c t v)) :
    Agree n (Time.west (frame x t) j) v := by
  have g := (law c t).preserve z
  rwa [←physical h,recover] at g

theorem roll (n t : Nat) (v : Tape) :
    flow idleClock (36720*n+t) v=flow idleClock t (flow idleClock (36720*n) v) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have e : input idleClock (36720*n+t)=input idleClock t := by
      simp only [input,idleClock,Table.clock,show (603+(36720*n+t))%68=(603+t)%68 by omega]
    rw [←Nat.add_assoc]
    simp only [flow,ih,e]

theorem turns (n : Nat) (v : Tape) :
    flow idleClock (36720*n) v=iterate (flow idleClock 36720) n v := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.mul_succ,roll,ih,iterate]

theorem delayed {v : Tape} {b : Bool} {a : Nat}
    (h : Loop.Incoming x (a+2^n*m) b 0)
    (z : Agree n (Time.west x port) (rewind idleClock (due a) v)) :
    Agree n (Time.west (frame x (due (a+2^n*m))) port) v := by
  have g : Idle idleClock x port (due (a+2^n*m)) := h.2.1
  rw [physical g,show due (a+2^n*m)=36720*(2^n*m)+due a by unfold due;omega,roll,turns]
  have e := (law idleClock 36720).repeats n m (Time.west x port)
  have f := (law idleClock (due a)).preserve (n:=n) (fun i l => (e i l).trans (z i l))
  rwa [recover] at f

end Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Subtract.Delay
