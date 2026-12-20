import Rule30.LampStopBorrowSignedStart

/-!
Any truth table of the direction and final carry at one common
tick. The first seven pairs reset to agreed values, so the future
operand can be routed without knowing the result of this gate.
-/
namespace Rule30.LampStop.Borrow.Signed
open Diagonal (Digit)
open Diagonal.Packets (readAt)
open Triple (trim line advance process follow trimmed route partial_line)
open Grid.Revisit.PhaseCounter.Fork.Wake.Subtract.Delay
open Command (Op gate)
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 4600

def footer (k : Op) : List Digit := List.map Triple.digit <|
  match k.val with
  | 0 => [1,2,2,0,0,0,0,0]
  | 1 => [1,3,0,0,0,2,0,0]
  | 2 => [1,3,0,1,2,0,1,0]
  | 3 => [3,1,0,1,0,0,0,0]
  | 4 => [2,0,1,1,0,0,0,0]
  | 5 => [1,0,1,2,1,2,3,0]
  | 6 => [1,2,0,3,0,1,0,0]
  | 7 => [0,2,1,0,1,0,0,0]
  | 8 => [3,0,0,1,0,0,0,0]
  | 9 => [1,2,2,0,3,0,0,0]
  | 10 => [3,3,0,3,1,3,1,0]
  | 11 => [2,0,2,3,1,0,0,0]
  | 12 => [0,1,0,1,0,0,0,0]
  | 13 => [1,3,0,1,2,0,0,0]
  | 14 => [3,1,1,3,2,1,0,0]
  | _ => [1,2,3,0,0,0,0,0]

def pad (k : Op) : List Digit := List.map Triple.digit <|
  match k.val with
  | 0 => [2,1,2,2,2,0,2]
  | 1 => [2,1,2,0,2,0,2]
  | 2 => [2,0,2,0,2,0,2]
  | 3 => [2,1,2,2,1,2,0]
  | 4 => [2,1,2,2,2,0,2]
  | 5 => [0,2,1,2,2,1,2]
  | 6 => [2,0,2,0,2,0,0]
  | 7 => [2,0,2,0,2,0,2]
  | 8 => [2,1,2,2,2,0,2]
  | 9 => [0,1,2,1,2,1,2]
  | 10 => [2,1,2,2,1,2,0]
  | 11 => [2,1,2,2,1,2,0]
  | 12 => [2,1,2,2,1,2,0]
  | 13 => [1,2,2,0,2,1,2]
  | 14 => [2,1,2,0,2,0,2]
  | _ => [0,2,1,2,2,1,2]

@[simp] theorem footer_length : ∀k,(footer k).length=8 := by decide +kernel
@[simp] theorem pad_length : ∀k,(pad k).length=7 := by decide +kernel

theorem table : ∀(k : Op) (g h : Bool),
    trim (process (key g h) (footer k))=pad k ++ [(false,gate k h g)] := by
  decide +kernel

def tail (k : Op) (v : List Digit) := footer k ++ route (pad k) v

theorem exit {x : Row} {j : Int} {t : Nat} {g h : Bool} {k : Op} {v : List Digit}
    (a : Reads x (j-1) t (tail k v)) (e : trim (line x j t 8)=key g h) :
    Port (run x (t+15)) (j+14-↑(t+15:Nat)) (gate k h g) v := by
  obtain ⟨p,y⟩ := follow (j:=j) (n:=8) (footer k) _ a
  rw [footer_length] at p y
  rw [trimmed _ _ (by simp),e] at p
  have z : trim (line x j (t+8) 8)=pad k++[(false,gate k h g)] := by rw [p,table]
  have f : trim (line x j (t+8) 7)=pad k := by
    rw [←Triple.take_line x j _ _ 8 (by decide),z]
    rw [←pad_length k,List.take_left]
  have u : (trim (line x j (t+8) 8)).getD 7 (false,false)=(false,gate k h g) := by
    rw [z,List.getD,List.getElem?_append_right (by simp),pad_length]
    rfl
  have b := Triple.port y f (Triple.get_line (by decide : 7<8) u)
  rw [show j+2*↑(7:Nat)=j+14 by omega] at b
  exact b

end Rule30.LampStop.Borrow.Signed
