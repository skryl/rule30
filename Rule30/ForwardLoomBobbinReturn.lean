import Rule30.ForwardLoomBobbinCompare
import Rule30.ForwardLoomBobbinLogicTap

/-! Arbitrary independent data survive any specified number of complete Bobbin generations and control the next write on the actual binary tape. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return
open HiddenTile.Ivy.Fifo (Word line table takeOne tick)
open Depth (lift liftOne digits blocks)
set_option maxHeartbeats 1400000

/-- Each letter becomes a word of length five or ten on the first
return, even though all input records have the same length. -/
def token (b : Bool) := if b then B++O else P
def tape (u : Word) := u.flatMap token

theorem token_head (b : Bool) : (token b).head?=some (!b) := by cases b <;> rfl

theorem tape_append (u v : Word) : tape (u++v)=tape u++tape v := by
  simp only [tape,List.flatMap_append]

theorem tape_length (u : Word) : (tape u).length=5*(u.length+u.count true) := by
  induction u with
  | nil => rfl
  | cons b u ih =>
    rw [tape,List.flatMap_cons,List.length_append,←tape,ih]
    cases b <;> simp [token,B,O,P,List.count_cons] <;> omega

theorem tape_read (u : Word) : scan 0 (tape u)=⟨0,digits u⟩ := by
  induction u with
  | nil => rfl
  | cons b u ih =>
    rw [tape,List.flatMap_cons,←tape,scan.append,
      show (scan 0 (token b)).write=0 by cases b <;> rfl,ih]
    cases b <;> rfl

theorem born (u : Word) : children (digits (lift u))=tape u := by
  induction u with
  | nil => rfl
  | cons b u ih =>
    rw [lift,List.flatMap_cons,←lift,digits,List.map_append,←digits,←digits,
      children,List.flatMap_append,←children,←children,ih,tape,tape,List.flatMap_cons]
    cases b <;> rfl

def expand (u : Word) : Nat → Word
  | 0 => u
  | n+1 => lift (expand u n)

theorem expand_add (u : Word) (r s : Nat) :
    expand u (r+s)=expand (expand u r) s := by
  induction s with
  | zero => rfl
  | succ s ih => rw [Nat.add_succ,expand,ih,expand]

theorem expand_append (u v : Word) (r : Nat) :
    expand (u++v) r=expand u r++expand v r := by
  induction r with
  | zero => rfl
  | succ r ih => simp only [expand,ih,lift,List.flatMap_append]

def input (u : Word) (n : Nat) := blocks (expand u n)

theorem layer (u : Word) (m n : Nat) :
    turns (scan 0 (input u (m+n))) n=⟨0,digits (expand u m)⟩ := by
  induction n generalizing m with
  | zero => exact Depth.readBlocks _
  | succ n ih =>
    rw [turns,show m+(n+1)=m+1+n by omega,ih (m+1)]
    exact (Depth.decode _).1

/-- Remove one full level per generation. This identifies the actual binary
queue, including every zero and every variable-length record. -/
theorem written (u : Word) (m n : Nat) :
    let w := input u (m+1+n)
    line source w (stamp w (n+1))=tape (expand u m) := by
  dsimp only
  rw [stamp,produced,Fifo.exact,layer]
  exact born _

theorem terminal (u : Word) (n : Nat) :
    let w := input u (n+1)
    line source w (stamp w (n+1))=tape u := by
  have h := written u 0 n
  rwa [show 0+1+n=n+1 by omega] at h

theorem phaseZero (u : Word) (m n : Nat) :
    let w := input u (m+n)
    phase (stamp w n)=0 := by
  induction n generalizing m with
  | zero => rfl
  | succ n =>
    dsimp only
    rw [stamp]
    have e := layer u (m+1) n
    have p := congrArg State.write e
    rw [←Fifo.exact,read,scan.write,show m+1+n=m+(n+1) by omega] at p
    exact p

end Rule30.ForwardLoom.Bobbin.Fifo.Return
