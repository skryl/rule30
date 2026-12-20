import Rule30.BobbinLogicReturnCut
import Rule30.BobbinLogicEnergyResult

/-! Three consecutive count-dependent cursor updates without a separate
controller. A cut in the last repeated unit initiates division. Later
units divide a second time, retaining a factor of two or three. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Spindle
open Action (rep)
open Drift (Sends)
open Cut (ring)
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def factor (k : Bool) : Nat := if k then 3 else 2
def base (k : Bool) : Digit := if k then 3 else 2
def start (k : Bool) : Tape :=
  if k then [0,0,0,1,0,0,3,1,1,1,3,3,3,3,3,3,1,3,3,3,3] else [0,0,3,1,1,4,0,0,0,1]
def stop (k : Bool) := if k then 14 else 4
def schedule (k : Bool) : Tape :=
  if k then [2,0,4,1,1,3,1] else [2,0,0,1,4,3,0,2]
def middle (k : Bool) : Tape :=
  if k then [1,3,3,3,3,3,3,3,2,1,3] else [3,3,3,3,3,3,3,4,2,3,2]
def split (k : Bool) := if k then 8 else 7
def bar (k : Bool) : Tape := if k then [0,1,2,3,4] else [1,2,0,1,4,0,3,4,2,3]
def input (k : Bool) (n : Nat) :=
  Energy.literal 2 (rep (start k) n++(start k).take (stop k))

theorem low (k : Bool) (n : Nat) :
    (turn (scan 0 (input k n))).write=phase n-base k := by
  have u : Cut.size (start k)=5 := by cases k <;> rfl
  have f : ∀j : Digit, (Cut.fringe 2 (start k) (stop k) j.val).write=j-base k := by
    decide +revert +kernel
  have h := Cut.advance 2 (start k) (stop k) (n%5) (n/5)
  rw [u,Nat.div_add_mod] at h
  rw [input,Energy.install]
  change (turn (ring 2 (start k) (stop k) n)).write=_
  rw [h]
  exact f (phase n)

theorem pulse (k : Bool) :
    Sends (schedule k) (rep (start k) 5) (schedule k) (middle k) := by
  apply Reel.sound;cases k <;> decide +kernel

theorem edge (k : Bool) :
    Sends (schedule k) (rep (start k) (factor k)++(start k).take (stop k))
      ((schedule k).tail++[base k]) ((middle k).take (split k)) := by
  apply Reel.sound;cases k <;> decide +kernel

theorem first (k : Bool) (m : Nat) :
    turns (scan 0 (input k (5*m+factor k))) (schedule k).length =
      ring (base k) (middle k) (split k) m := by
  have a := Sends.join (Fifo.Scale.copies (pulse k) m) (edge k)
  have z := Fifo.Scale.closes (p:=2) (q:=base k) (i:=schedule k)
    (a:=rep (rep (start k) 5) m++(rep (start k) (factor k)++(start k).take (stop k)))
    (by rw [a.1];cases k <;> rfl)
  rw [a.2] at z
  rw [input,Energy.install,rep.add,rep.mul,List.append_assoc]
  exact z

def address (k : Bool) (a : Digit) : Digit := (if k then 0 else 4)+3*a
def length (k : Bool) (a : Digit) : Nat := if k then 3*a.val+1 else 4*a.val
def chunk (k : Bool) := rep (bar k) (factor k)
def register (k : Bool) (a : Digit) (n : Nat) :=
  ring (address k a) (chunk k) (length k a) n

theorem second (k : Bool) (a : Digit) (n : Nat) :
    turn (ring (base k) (middle k) (split k) (5*n+a.val))=register k a n := by
  have u : Cut.size (middle k)=5 := by cases k <;> rfl
  have b : Cut.row (base k) (middle k)=chunk k := by cases k <;> decide +kernel
  have f : Cut.fringe (base k) (middle k) (split k) a.val=
      ⟨address k a,(chunk k).take (length k a)⟩ := by decide +revert +kernel
  have h := Cut.advance (base k) (middle k) (split k) a.val n
  rw [u,b,f] at h
  exact h

def bias (k : Bool) (a : Digit) : Digit :=
  if k then match a.val with
    | 0 => 0 | 1 => 4 | 2 => 2 | 3 => 1 | _ => 4
  else match a.val with
    | 0 => 4 | 1 => 2 | 2 => 1 | 3 => 0 | _ => 3

def gain (k : Bool) : Digit := if k then 3 else 4
def output (k : Bool) (a b : Digit) := bias k a+gain k*b

theorem third (k : Bool) (a b : Digit) (n : Nat) :
    (turn (register k a (5*n+b.val))).write=output k a b := by
  have u : Cut.size (chunk k)=5 := by cases k <;> rfl
  have f : (Cut.fringe (address k a) (chunk k) (length k a) b.val).write=
      output k a b := by decide +revert +kernel
  have h := Cut.advance (address k a) (chunk k) (length k a) b.val n
  rw [u] at h
  rw [register,h];exact f

def run (k : Bool) (n : Nat) (a b : Digit) :=
  input k (5*(5*(5*n+b.val)+a.val)+factor k)

theorem binary (k : Bool) (n : Nat) (a b : Digit) :
    let x := run k n a b
    let h := (schedule k).length
    read x (stamp x (h+1))=register k a (5*n+b.val) ∧
    (read x (stamp x (h+2))).write=output k a b := by
  dsimp only [run]
  simp only [Fifo.exact,show (schedule k).length+2=(schedule k).length+1+1 by rfl]
  have h : turns (scan 0 (run k n a b)) ((schedule k).length+1)=register k a (5*n+b.val) := by
    rw [run,turns,first,second]
  constructor
  · exact h
  · change (turn (turns (scan 0 (run k n a b)) ((schedule k).length+1))).write=_
    rw [h,third]

theorem distinct (k : Bool) (a b c d : Digit)
    (x : address k a=address k c) (y : output k a b=output k c d) :
    a=c ∧ b=d := by
  have injective : ∀s t : Digit,address k s=address k t → s=t := by decide +revert
  have injective' : ∀p s t : Digit,p+gain k*s=p+gain k*t → s=t := by decide +revert
  have z := injective a c x
  rw [←z] at y
  exact ⟨z,injective' _ _ _ y⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Spindle
