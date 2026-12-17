import Rule30.BobbinLogicDialColumn

/-! Equal-length rows can deliver successor programs of different lengths.
With three constant highs and two selected ones, a row emits two, three,
or no digit after three passes. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Reel.Dial
open HiddenTile.Ivy.Fifo (Word)
open Drift (Sends flat)
set_option Elab.async false

abbrev Rows := Digit → Word

def high : Word → Digit
  | true :: _ => 4
  | _ => 1

def low : Word → Digit
  | false :: _ => 4
  | _ => 1

def record (w : Word) : Tape := [1,1,1,high w,low w]

def pad : Nat → Word → Tape
  | 0,_ => []
  | k+1,w => record w ++ pad k w.tail

theorem record_ok (w : Word) :
    Sends [3,3,3] (record w) [3,3,3] (middle (w.take 1)) := by
  apply sound
  cases w with
  | nil => decide +kernel
  | cons b w =>
    cases b <;> simp only [record,high,low,List.take_succ_cons,List.take_zero] <;> decide +kernel

theorem pad_ok {k : Nat} {w : Word} (h : w.length ≤ k) :
    Sends [3,3,3] (pad k w) [3,3,3] (middle w) := by
  induction k generalizing w with
  | zero =>
    have e : w = [] := List.length_eq_zero_iff.mp (by omega)
    subst w
    exact Sends.empty _
  | succ k ih =>
    have h' : w.tail.length ≤ k := by rw [List.length_tail]; omega
    have g := (record_ok w).join (ih h')
    have s : middle (w.take 1) ++ middle w.tail = middle w := by cases w <;> rfl
    rw [s] at g
    exact g

def constant (w : Tape) : Form := .literal (Drift.deposit 31 w)

theorem constant_ok (w : Tape) (N : Nat) :
    Sends (flat 31) (material N (constant w)) (flat 31) w := Drift.deposit_ok _ _

def unit (u : Rows) : Form :=
  .join (.join (constant [1,1,1]) (column (fun a => high (u a)))) (column (fun a => low (u a)))

theorem unit_ok (u : Rows) (N : Nat) :
    Sends (flat 31) (material N (unit u)) (flat 31) (record (u (phase N))) :=
  ((constant_ok _ N).join (column_ok _ N)).join (column_ok _ N)

def stream : Nat → Rows → Form
  | 0,_ => .literal []
  | k+1,u => .join (unit u) (stream k (fun a => (u a).tail))

theorem stream_ok (k : Nat) (u : Rows) (N : Nat) :
    Sends (flat 31) (material N (stream k u)) (flat 31) (pad k (u (phase N))) := by
  induction k generalizing u with
  | zero => exact Sends.empty _
  | succ k ih => exact (unit_ok u N).join (ih _)

end Rule30.ForwardLoom.Bobbin.Fifo.Reel.Dial
