import Rule30.LampStopBorrowTripleExit

/-!
Four temporal pairs per input bit. One live bit selects the direction
throughout the word. The other is the propagated carry or borrow.
The adjusted operand appears on a physical wire first. Six ticks later
the very same site shows the direction, beside the encoded result.
-/
namespace Rule30.LampStop.Borrow.Signed
open Diagonal (Digit)
open Diagonal.Packets (readAt)
open Triple (trim line advance process follow trimmed route partial_line)
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 4500

def key (g h : Bool) := List.map Triple.digit <| match g,h with
  | false,false => [0,0,1,2,2,0,1,2]
  | false,true => [0,0,1,2,2,0,2,1]
  | true,false => [0,0,0,2,0,2,0,2]
  | true,true => [0,0,0,0,0,2,0,2]

def packet (q : Bool) := (if q then [0,0,0,0] else [3,3,1,3]).map Triple.digit
def program (w : List Bool) := w.flatMap packet
def operand (g : Bool) (w : List Bool) := w.map (fun q => q ^^ g)
def output (g h : Bool) (w : List Bool) := operand g (result h (operand g w))
def flag (g h : Bool) (w : List Bool) := last h (operand g w)

@[simp] theorem packet_length (q : Bool) : (packet q).length=4 := by cases q <;> rfl
@[simp] theorem program_length (w : List Bool) : (program w).length=4*w.length := by
  induction w with
  | nil => rfl
  | cons q w ih =>
    rw [program,List.flatMap_cons,List.length_append,packet_length,List.length_cons,←program,ih]
    omega
@[simp] theorem operand_length (g : Bool) (w : List Bool) : (operand g w).length=w.length := by
  simp [operand]
@[simp] theorem output_length (g h : Bool) (w : List Bool) : (output g h w).length=w.length := by
  simp [output]

def pair (s w : List Digit) (n i : Nat) := (process s (w.take n)).getD i (false,false)

theorem circuit (g h q : Bool) :
    let s := key g h
    let p := packet q
    let u := q ^^ g
    pair s p 1 2=(false,u) ∧
    (pair s p 4 5).2=g ∧ (pair s p 2 7).1=(u ^^ h) ∧
    trim (process s p)=key g (carry h u) := by
  cases g <;> cases h <;> cases q <;> decide +kernel

def Ready (x : Row) (j : Int) (t : Nat) (g h : Bool) (w : List Bool) (v : List Digit) :=
  Reads x (j-1) t (program w++v) ∧ trim (line x j t 8)=key g h

variable {x : Row} {j : Int} {t : Nat} {g h q : Bool} {w : List Bool} {v : List Digit}

theorem Ready.next (e : Ready x j t g h (q::w) v) :
    Ready x j (t+4) g (carry h (q ^^ g)) w v := by
  obtain ⟨a,k⟩ := e
  rw [program,List.flatMap_cons,List.append_assoc] at a
  obtain ⟨r,d⟩ := follow (j:=j) (n:=8) (packet q) _ a
  rw [packet_length] at r d
  rw [trimmed _ _ (by simp),k] at r
  exact ⟨d,by rw [r];exact (circuit g h q).2.2.2⟩

theorem Ready.done (e : Ready x j t g h w v) :
    Reads x (j-1) (t+4*w.length) v ∧
    trim (line x j (t+4*w.length) 8)=key g (flag g h w) := by
  induction w generalizing t h with
  | nil => exact e
  | cons q w ih =>
    rw [List.length_cons,show t+4*(w.length+1)=t+4+4*w.length by omega]
    exact ih e.next

end Rule30.LampStop.Borrow.Signed
