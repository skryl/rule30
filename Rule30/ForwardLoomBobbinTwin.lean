import Rule30.ForwardLoomBobbinTriangle
import Rule30.ForwardLoomBobbinReturnTap

/-! A register of arbitrary many independent bits. After each three full Bobbin sweeps every pair gains one Y record and its data symbol returns at a known position. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Twin
open HiddenTile.Ivy.Fifo (Word line table takeOne tick)
set_option maxHeartbeats 1600000

/-- One Y followed or preceded by one X. -/
def pair (b : Bool) : Word := [b,!b]
def pairs (u : Word) := u.flatMap pair
def input (u : Word) := raised (pairs u)

def chunk (m : Nat) (w : Word) (b : Bool) :=
  copies Y m ++ if b then w++Y else Y++w
def tape (m : Nat) (w u : Word) := u.flatMap (chunk m w)
def width (m : Nat) := 5*(m+2)
def size (m n : Nat) := width m*n

theorem sizeFive (m n : Nat) : size m n=5*((m+2)*n) := Nat.mul_assoc ..

theorem initialLength (u : Word) : (input u).length=10*u.length+4 := by
  have z : ((pairs u).flatMap Logic.bit).length=10*u.length := by
    induction u with
    | nil => rfl
    | cons b u ih =>
      rw [pairs,List.flatMap_cons,←pairs,List.flatMap_append,List.length_append,ih,
        List.length_cons,Nat.mul_succ]
      rw [show ((pair b).flatMap Logic.bit).length=10 by cases b <;> rfl,Nat.add_comm]
  rw [input,raised,List.length_append,z]
  rfl

theorem count {w : Word} (l : w.length=5) (u : Word) (m : Nat) :
    (tape m w u).length=size m u.length := by
  induction u with
  | nil => rfl
  | cons b u ih =>
    rw [tape,List.flatMap_cons,←tape,List.length_append,ih,chunk,
      List.length_append,copies.length,size,size,List.length_cons,Nat.mul_succ]
    have ly : Y.length=5 := rfl
    split <;> rw [List.length_append,l,ly,width] <;> omega

theorem join (m : Nat) (w a b : Word) :
    tape m w (a++b)=tape m w a++tape m w b := List.flatMap_append

theorem cases_written (m : Nat) (v : Digit) (u : Word) :
    children (lanes (pairs u) m v)=tape m (birth v) u := by
  have e (a b : Word) : children (lanes (a++b) m v)=
      children (lanes a m v)++children (lanes b m v) := by
    simp only [children,lanes,List.flatMap_append]
  induction u with
  | nil => rfl
  | cons b u ih =>
    rw [pairs,List.flatMap_cons,←pairs,e,ih,tape,tape,List.flatMap_cons]
    congr 1
    cases b
    · rw [show pair false=[false]++[true] from rfl,e,Triangle.suffix,
        show children (lanes [false] m v)=Y from rfl,chunk,if_neg (by decide)]
      rw [←List.append_assoc,show Y++copies Y m=copies Y (m+1) from rfl,
        copies.back,List.append_assoc]
    rw [show pair true=[true]++[false] from rfl,e,Triangle.suffix,
      show children (lanes [false] m v)=Y from rfl,chunk,if_pos rfl,List.append_assoc]

def start (u : Word) (m : Nat) := stamp (input u) (3*m+1)

theorem first (u : Word) (m : Nat) :
    line source (input u) (start u m)=tape m X u := by
  rw [start,stamp,produced,input,growth]
  exact cases_written m 2 u

theorem secondDate (u : Word) (m : Nat) :
    stamp (input u) (3*m+2)=start u m+size m u.length := by
  rw [stamp,←start,first,count (by rfl)]

theorem second (u : Word) (m : Nat) :
    line source (input u) (start u m+size m u.length)=tape m P u := by
  rw [←secondDate,stamp,produced,Fifo.exact,input,turns,stages]
  change children (send 4 (lanes (pairs u) m 2)).ones=_
  rw [stage1]
  exact cases_written m 0 u

theorem thirdDate (u : Word) (m : Nat) :
    stamp (input u) (3*m+3)=start u m+size m u.length+size m u.length := by
  rw [stamp,secondDate,second,count (by rfl)]

theorem third (u : Word) (m : Nat) :
    line source (input u) (start u m+size m u.length+size m u.length)=tape m Z u := by
  rw [←thirdDate,stamp,produced,Fifo.exact,input,turns,turns,stages]
  change children (turn (send 4 (lanes (pairs u) m 2))).ones=_
  rw [stage1]
  change children (send 4 (lanes (pairs u) m 0)).ones=_
  rw [stage2]
  exact cases_written m 4 u

theorem nextDate (u : Word) (m : Nat) :
    start u (m+1)=start u m+3*size m u.length := by
  rw [start,Nat.mul_succ,stamp,thirdDate,third,count (by rfl)]
  omega

def date (n : Nat) : Nat → Nat
  | 0 => 10*n+4
  | m+1 => date n m+3*size m n

theorem schedule (u : Word) (m : Nat) : start u m=date u.length m := by
  induction m with
  | zero =>
    change 0+(input u).length=10*u.length+4
    rw [Nat.zero_add,initialLength]
  | succ m ih => rw [nextDate,ih,date]

theorem aligned (n m : Nat) : date n m%5=4 := by
  induction m with
  | zero => rw [date];omega
  | succ m ih => rw [date,sizeFive];omega

end Rule30.ForwardLoom.Bobbin.Fifo.Twin
