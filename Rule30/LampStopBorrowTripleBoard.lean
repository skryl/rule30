import Rule30.LampStopBorrowTripleRead

/-!
The eighteen-cell header is independent of the operand. The same
twenty sites per bit and ten trailing sites work for all six modes.
No values outside this interval are prescribed.
-/
namespace Rule30.LampStop.Borrow.Triple
open Diagonal (Digit send)
open Diagonal.Packets (readAt)
open HiddenTile.Relay (put)
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000

def header (g h r : Bool) : List Digit := List.map digit <|
  match g,h,r with
  | true,true,true => [0,1,0,0,3,1,0,0,0]
  | true,false,true => [0,2,0,0,0,0,2,2,0]
  | false,true,false => [1,2,3,0,2,0,0,0,0]
  | true,false,false => [0,2,0,0,0,1,2,2,0]
  | false,false,true => [1,2,3,2,2,0,1,0,0]
  | _,_,_ => [1,2,3,2,2,0,0,0,0]

def fit (j : Int) (x : Row) (u : List Digit) : List Digit → Row
  | [] => x
  | a::v => setup j (fit (j+2) x [] v) a u
def load (j : Int) (x : Row) (g h r : Bool) (w : List Bool) :=
  fit j x (program w) (header g h r)

@[simp] theorem size (g h r : Bool) : (header g h r).length=9 := by
  cases g <;> cases h <;> cases r <;> rfl

theorem form (g h r : Bool) : trim (boot (header g h r))=key g h r := by
  cases g <;> cases h <;> cases r <;> decide +kernel

theorem same {x y : Row} {j : Int} (n : Nat) (f : ∀i,j≤i → x i=y i) :
    flat x j 0 n=flat y j 0 n := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    rw [flat,flat,ih (fun i l => f i (by omega))]
    simp only [readAt,run,Int.natCast_zero,Int.sub_zero,f (j+1-1) (by omega),f (j+1) (by omega)]

theorem installed (j : Int) (x : Row) (u s : List Digit) :
    flat (fit j x u s) j 0 s.length=s := by
  induction s generalizing j u with
  | nil => rfl
  | cons a s ih =>
    rw [List.length_cons,fit,flat,ports,same (y:=fit (j+2) x [] s) _ (fun i _ =>
      outside j _ _ _ i (by omega)),ih]

theorem limits (j : Int) (x : Row) (u s : List Digit) (i : Int)
    (h : i<j-2*↑u.length ∨ j+2*↑s.length≤i) : fit j x u s i=x i := by
  induction s generalizing j u with
  | nil => rfl
  | cons a s ih =>
    rw [List.length_cons] at h
    rw [fit,outside _ _ _ _ _ (by omega),ih _ _ (by simp;omega)]

theorem finite (j : Int) (x : Row) (g h r : Bool) (w : List Bool) (i : Int)
    (f : i<j-20*↑w.length-10 ∨ j+18≤i) : load j x g h r w i=x i :=
  limits _ _ _ _ _ (by rw [program_length,size];omega)

theorem western (j : Int) (x : Row) (g h r : Bool) (w : List Bool) (i : Int)
    (l : j-20*↑w.length-10≤i) (p : i<j) :
    load j x g h r w i=Diagonal.Packets.realize (tape (program w)) (i-(j-1)) := by
  have f := size g h r
  rw [load]
  cases e : header g h r with
  | nil => rw [e] at f;contradiction
  | cons d s => rw [fit,setup,if_pos (by rw [program_length];omega)]

theorem loaded (j : Int) (x : Row) {g h r : Bool} (v : Valid g h r) (w : List Bool) :
    Ready (load j x g h r w) j 0 g h r w := by
  refine ⟨?_,v,?_⟩
  · have f := size g h r
    rw [load]
    cases e : header g h r with
    | nil => rw [e] at f;contradiction
    | cons d s => exact operands _ _ _ _
  · have u := installed j x (program w) (header g h r)
    rw [size] at u
    rw [driven,load,u,form]

end Rule30.LampStop.Borrow.Triple
