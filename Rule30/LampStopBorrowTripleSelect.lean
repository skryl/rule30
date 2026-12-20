import Rule30.LampStopBorrowTripleWire

/-!
An output selection circuit after the common five-pair readout.
Each choice cleans the region before one control pair, allowing the
same continuation to execute independently of the input and borrows.
The third test excludes simultaneous first and third underflows.
-/
namespace Rule30.LampStop.Borrow.Triple
open Diagonal (Digit send)
open Diagonal.Packets (readAt)
open HiddenTile.Relay (put)
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000

inductive Mode where
  | first
  | second
  | third

def Mode.pick : Mode → Bool → Bool → Bool → Bool
  | .first,g,_,_ => g
  | .second,_,h,_ => h
  | .third,g,_,r => r && !g

def Mode.pad : Mode → List Digit
  | .first => [1,2].map digit
  | .second => [2,0,2,0,2].map digit
  | .third => [1,2,1,2,1,2,1,2].map digit

def Mode.suffix : Mode → List Digit
  | .first => [2].map digit
  | .second => [2,1,0].map digit
  | .third => [1,2,0,1,2].map digit

def Mode.more (m : Mode) (v : List Digit) := m.suffix ++ route m.pad v
def Mode.delay (m : Mode) := (stop++m.suffix).length+m.pad.length
def Mode.distance (m : Mode) : Int := 2*↑m.pad.length

theorem Mode.bound (m : Mode) : m.pad.length<9 := by cases m <;> decide

theorem decode (m : Mode) (g h r : Bool) (p : Valid g h r) :
    let z := trim (process (key g h r) (stop++m.suffix))
    z.take m.pad.length=m.pad ∧ z.getD m.pad.length (false,false)=(false,m.pick g h r) := by
  unfold Valid at p
  cases m <;> cases g <;> cases h <;> cases r <;> first | solve | simp at p | decide +kernel

theorem take_line (x : Row) (j : Int) (t n a : Nat) (l : n≤a) :
    (trim (line x j t a)).take n=trim (line x j t n) := by
  induction n generalizing j t a with
  | zero => rfl
  | succ n ih =>
    cases a with
    | zero => omega
    | succ a =>
      simp only [line,trim,List.map_cons,List.take_succ_cons,List.cons.injEq,true_and]
      exact ih _ _ _ (by omega)

theorem get_line {x : Row} {j : Int} {t a n : Nat} {d : Bool} (l : n<a)
    (p : (trim (line x j t a)).getD n (false,false)=(false,d)) :
    readAt x (j+2*↑n+1) (t+n)=(false,d) := by
  induction n generalizing j t a with
  | zero =>
    cases a with
    | zero => omega
    | succ a =>
      change ((readAt x (j+1) t).1,!(readAt x (j+1) t).1 &&
        (readAt x (j+1) t).2)=(false,d) at p
      simp only [Int.natCast_zero,Int.mul_zero,Int.add_zero,Nat.add_zero]
      cases e : readAt x (j+1) t with
      | mk b c => rw [e] at p;cases b <;> simp_all
  | succ n ih =>
    cases a with
    | zero => omega
    | succ a =>
      rw [show j+2*↑(n+1:Nat)+1=j+2+2*↑n+1 by omega,show t+(n+1)=t+1+n by omega]
      exact ih (a:=a) (by omega) p

variable {x : Row} {j : Int} {t : Nat} {g h r : Bool} {w : List Bool} {v : List Digit} {m : Mode}

theorem dock (a : Reads x (j-1) t (stop++m.more v)) (p : Valid g h r)
    (e : trim (line x j t 9)=key g h r) :
    Port (run x (t+m.delay)) (j+m.distance-↑(t+m.delay:Nat)) (m.pick g h r) v := by
  rw [Mode.more,←List.append_assoc] at a
  obtain ⟨z,c⟩ := follow (j:=j) (n:=9) (stop++m.suffix) _ a
  rw [trimmed _ _ (by simp [stop]),e] at z
  have d := decode m g h r p
  dsimp only at d
  rw [←z] at d
  rw [Mode.delay,←Nat.add_assoc]
  apply port c _
  · exact get_line m.bound d.2
  · exact (take_line x j _ _ _ (Nat.le_of_lt m.bound)).symm.trans d.1

end Rule30.LampStop.Borrow.Triple
