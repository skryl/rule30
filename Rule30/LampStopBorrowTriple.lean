import Rule30.LampStopBorrowArithmetic

/-!
A nine-pair serial interface for three binary decrements.
The staggered pairs are sampled a tick apart. At the start of
a packet the second bit of a pair beginning with 1 is irrelevant.
The staggered representation and its initialization from an ordinary
row work at arbitrary depth.
-/
namespace Rule30.LampStop.Borrow.Triple
open Diagonal (Digit send)
open Diagonal.Packets (readAt)
open HiddenTile.Relay (put)
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000

def line (x : Row) (j : Int) (t : Nat) : Nat → List Digit
  | 0 => []
  | n+1 => readAt x (j+1) t :: line x (j+2) (t+1) n

def flat (x : Row) (j : Int) (t : Nat) : Nat → List Digit
  | 0 => []
  | n+1 => readAt x (j+1) t :: flat x (j+2) t n

def trim (w : List Digit) := w.map fun d => (d.1, !d.1 && d.2)
def adjacent (w : List Digit) := List.zipWith send w w.tail
def start (w : List Digit) : Nat → List Digit
  | 0 => []
  | n+1 => w.headD (false,false) :: start (adjacent w) n
def boot (w : List Digit) := start w w.length

def advance (u : Digit) : List Digit → List Digit
  | [] => []
  | d::w => send u d :: advance (send u d) w

def process (s : List Digit) : List Digit → List Digit
  | [] => s
  | d::u => process (advance d s) u

def digit : Nat → Digit
  | 0 => (false,false)
  | 1 => (false,true)
  | 2 => (true,false)
  | _ => (true,true)

def packet (q : Bool) := (if q then [3,2,2,2,0,1,3,3,0,0] else
  [0,0,3,0,3,0,0,3,0,3]).map digit

def stop := [0,3,3,1,0].map digit

def program : List Bool → List Digit
  | [] => stop
  | q::w => packet q ++ program w

def Valid (g h r : Bool) := h=true → g=r

def key (g h r : Bool) : List Digit := List.map digit <|
  match g,h,r with
  | true,true,true => [0,1,2,2,0,2,0,2,1]
  | true,false,true => [0,2,0,2,0,2,0,2,0]
  | false,true,false => [1,2,2,0,1,2,1,2,1]
  | true,false,false => [0,2,0,2,0,2,1,2,1]
  | false,false,true => [1,2,2,0,0,2,1,2,1]
  | _,_,_ => [1,2,2,0,0,2,1,2,0]

def Ready (x : Row) (j : Int) (t : Nat) (g h r : Bool) (w : List Bool) :=
  Reads x (j-1) t (program w) ∧ Valid g h r ∧ trim (line x j t 9) = key g h r

@[simp] theorem packet_length (q : Bool) : (packet q).length=10 := by cases q <;> rfl
@[simp] theorem program_length (w : List Bool) : (program w).length=10*w.length+5 := by
  induction w with
  | nil => rfl
  | cons q w ih => rw [program,List.length_append,packet_length,ih,List.length_cons];omega

@[simp] theorem flat_length (x : Row) (j : Int) (t n : Nat) : (flat x j t n).length=n := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih => rw [flat,List.length_cons,ih]

theorem neighbor (x : Row) (j : Int) (t n : Nat) :
    adjacent (flat x j t (n+1))=flat x (j+2) (t+1) n := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    have e := localStep x (j+2) t
    rw [show j+2-1=j+1 by omega] at e
    rw [flat,flat,flat,e,←ih]
    rfl

theorem driven (x : Row) (j : Int) (t n : Nat) : line x j t n=boot (flat x j t n) := by
  induction n generalizing t j with
  | zero => rfl
  | succ n ih =>
    rw [line,ih,boot,boot,flat_length,flat_length,start,neighbor]
    rfl

theorem step (x : Row) (j : Int) (t n : Nat) :
    line x j (t+1) n=advance (readAt x (j-1) t) (line x j t n) := by
  induction n generalizing j t with
  | zero => rfl
  | succ n ih =>
    rw [line,line,ih,show j+2-1=j+1 by omega,localStep,advance]

theorem reduced (u : Digit) (s : List Digit) :
    advance u (trim s)=advance u s := by
  induction s generalizing u with
  | nil => rfl
  | cons d s ih =>
    have e : send u (d.1,!d.1 && d.2)=send u d := by
      rcases d with ⟨a,b⟩
      cases a <;> cases b <;> rfl
    change advance u ((d.1,!d.1 && d.2)::trim s)=_
    rw [advance,advance,e,ih]

end Rule30.LampStop.Borrow.Triple
