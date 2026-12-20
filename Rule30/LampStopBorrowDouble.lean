import Rule30.LampStopBorrowArithmetic

/-!
Two successive conditional decrements. Three adjacent diagonal
pairs at staggered times carry two borrow states. Six incoming
pairs per bit restore the same interface. The first output goes
directly through the middle pair and into the next operation.
-/
namespace Rule30.LampStop.Borrow.Double
open Diagonal (Digit send)
open Diagonal.Packets (readAt)
open HiddenTile.Relay (put)
set_option Elab.async false
set_option maxHeartbeats 2200000
set_option maxRecDepth 5000

abbrev State := Digit × Digit × Digit
def state (g h y : Bool) : State := ((false,g),(true,y),(false,!h))
def line (x : Row) (j : Int) (t : Nat) : State :=
  (readAt x (j+1) t,readAt x (j+3) (t+1),readAt x (j+5) (t+2))

def advance (u : Digit) (s : State) : State :=
  let a := send u s.1
  let b := send a s.2.1
  (a,b,send b s.2.2)

def packet (q : Bool) : List Digit :=
  [(q,q),(false,q),(q,q),(q,q),(q,q),(false,false)]

def program : List Bool → List Digit
  | [] => []
  | q::w => packet q ++ program w

def process (s : State) : List Digit → State
  | [] => s
  | u::w => process (advance u s) w

theorem step (x : Row) (j : Int) (t : Nat) :
    line x j (t+1)=advance (readAt x (j-1) t) (line x j t) := by
  have h := localStep x j t
  have k := localStep x (j+2) (t+1)
  have l := localStep x (j+4) (t+2)
  rw [show j+2+1=j+3 by omega,show j+2-1=j+1 by omega,h] at k
  rw [show j+4+1=j+5 by omega,show j+4-1=j+3 by omega,k] at l
  rw [line,h,k,l]
  rfl

theorem circuit (q g h y : Bool) :
    let r := q ^^ g
    advance (q,q) (state g h y)=((false,r),(true,!r),(r,r ^^ h)) ∧
    process (state g h y) (packet q)=state (carry g q) (carry h r) (!carry g q) := by
  cases q <;> cases g <;> cases h <;> cases y <;> decide

@[simp] theorem packet_length (q : Bool) : (packet q).length=6 := rfl
@[simp] theorem program_length (w : List Bool) : (program w).length=6*w.length := by
  induction w with
  | nil => rfl
  | cons q w ih => rw [program,List.length_append,packet_length,ih,List.length_cons];omega

variable {x : Row} {j : Int} {t : Nat} {g h q y : Bool} {w : List Bool}

theorem follow (u v : List Digit) (a : Reads x (j-1) t (u++v)) :
    line x j (t+u.length)=process (line x j t) u ∧
      Reads x (j-1) (t+u.length) v := by
  induction u generalizing t with
  | nil => exact ⟨rfl,a⟩
  | cons d u ih =>
    have e : readAt x (j-1) t=d := by simpa using a 0 (by simp)
    have l : Reads x (j-1) (t+1) (u++v) := by
      intro n f
      rw [show t+1+n=t+(n+1) by omega,a _ (by simpa using f)]
      rfl
    rw [List.length_cons,show t+(u.length+1)=t+1+u.length by omega,process,←e,←step]
    exact ih l

theorem block (a : Reads x (j-1) t (program (q::w))) (s : line x j t=state g h y) :
    let r := q ^^ g
    line x j (t+1)=((false,r),(true,!r),(r,r ^^ h)) ∧
    line x j (t+6)=state (carry g q) (carry h r) (!carry g q) ∧
    Reads x (j-1) (t+6) (program w) := by
  have e : readAt x (j-1) t=(q,q) := by simpa [program,packet] using a 0 (by simp)
  obtain ⟨k,l⟩ := follow (j:=j) (packet q) (program w) a
  rw [packet_length,s,(circuit q g h y).2] at k
  exact ⟨by rw [step,s,e];exact (circuit q g h y).1,k,l⟩

end Rule30.LampStop.Borrow.Double
