import Rule30.ForwardLoomBobbinTwinRead

/-! The expanding Bobbin lanes at a shared command. Only two integers, the number of records and their total weight, determine the command of each complete sweep. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Index
open HiddenTile.Ivy.Fifo (Word line table takeOne tick)
set_option maxHeartbeats 1600000

def band (u : Word) (m : Nat) (v : Digit) := children (lanes u m v)
def width (n h m : Nat) := 5*(n+m*h)
def clock (n h : Nat) : Nat → Nat
  | 0 => 5*n+4
  | m+1 => clock n h m+3*width n h m

theorem join (a b : Word) (m : Nat) (v : Digit) :
    band (a++b) m v=band a m v++band b m v := by
  simp only [band,children,lanes,List.flatMap_append]

theorem width_eq (u : Word) (m : Nat) (v : Digit) (l : (birth v).length=5) :
    (band u m v).length=width u.length (u.count true) m := by
  induction u with
  | nil => simp [band,children,lanes,width]
  | cons b u ih =>
    rw [show b::u=[b]++u from rfl,join,List.length_append,ih]
    cases b
    · rw [show band [false] m v=Y by rfl,show Y.length=5 by rfl]
      simp [width,List.count_cons];omega
    rw [band,Triangle.suffix,List.length_append,copies.length,l,
      show Y.length=5 by rfl]
    simp [width,List.count_cons,Nat.mul_succ];omega

theorem seed (u : Word) : (raised u).length=5*u.length+4 := by
  have h : (u.flatMap Logic.bit).length=5*u.length := by
    induction u with
    | nil => rfl
    | cons b u ih =>
      rw [List.flatMap_cons,List.length_append,ih,List.length_cons,Nat.mul_succ,
        show (Logic.bit b).length=5 by cases b <;> rfl,Nat.add_comm]
  rw [raised,List.length_append,h]
  rfl

def start (u : Word) (m : Nat) := stamp (raised u) (3*m+1)

theorem first (u : Word) (m : Nat) :
    line source (raised u) (start u m)=band u m 2 := by
  rw [start,stamp,produced,growth]
  rfl

theorem next (u : Word) (m : Nat) :
    stamp (raised u) (3*m+2)=start u m+width u.length (u.count true) m := by
  rw [stamp,←start,first,width_eq _ _ _ rfl]

theorem second (u : Word) (m : Nat) :
    line source (raised u) (stamp (raised u) (3*m+2))=band u m 0 := by
  rw [stamp,produced,Fifo.exact,turns,stages]
  change children (send 4 (lanes u m 2)).ones=_
  rw [stage1]
  rfl

theorem third (u : Word) (m : Nat) :
    line source (raised u) (stamp (raised u) (3*m+3))=band u m 4 := by
  rw [stamp,produced,Fifo.exact,turns,turns,stages]
  change children (turn (send 4 (lanes u m 2))).ones=_
  rw [stage1]
  change children (send 4 (lanes u m 0)).ones=_
  rw [stage2]
  rfl

theorem thirdDate (u : Word) (m : Nat) :
    stamp (raised u) (3*m+3)=start u m+2*width u.length (u.count true) m := by
  rw [stamp,second,width_eq _ _ _ rfl,next]
  omega

theorem aligned (u : Word) (m : Nat) : start u m=clock u.length (u.count true) m := by
  induction m with
  | zero =>
    change 0+(raised u).length=5*u.length+4
    rw [Nat.zero_add,seed]
  | succ m ih =>
    rw [start,Nat.mul_succ,stamp,third,width_eq _ _ _ rfl,thirdDate,ih,clock]
    omega

def date (n h m : Nat) := clock n h m+2*width n h m

theorem arrival (u : Word) (m : Nat) :
    line source (raised u) (date u.length (u.count true) m)=band u m 4 := by
  rw [date,←aligned,←thirdDate,third]

theorem residue (n h m : Nat) : date n h m%5=4 := by
  have a : clock n h m%5=4 := by
    induction m with
    | zero => rw [clock];omega
    | succ m ih => rw [clock,width];omega
  rw [date,width]
  omega

end Rule30.ForwardLoom.Bobbin.Fifo.Index
