import Rule30.LampStopBorrowTripleSelect

/-!
A continuation independent of the borrowed values. Reading out all
three differences and flags is compatible with running an arbitrary
subsequent instruction stream at a selected port.
-/
namespace Rule30.LampStop.Borrow.Triple
open Diagonal (Digit send)
open Diagonal.Packets (readAt)
open HiddenTile.Relay (put)
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000

def Mode.value (m : Mode) (g h r : Bool) (w : List Bool) :=
  m.pick (last g w) (last h (result g w)) (last r (result h (result g w)))

def Mode.code (m : Mode) (w : List Bool) (v : List Digit) := program w ++ m.more v
def Mode.time (m : Mode) (t : Nat) (w : List Bool) := t+10*w.length+m.delay
def Mode.place (m : Mode) (j : Int) (t : Nat) (w : List Bool) :=
  j+m.distance-↑(m.time t w)

variable {x : Row} {j : Int} {t : Nat} {g h r : Bool} {w : List Bool} {v : List Digit} {m : Mode}

theorem transfer (a : Reads x (j-1) t (m.code w v)) (p : Valid g h r)
    (e : trim (line x j t 9)=key g h r) :
    Port (run x (m.time t w)) (m.place j t w) (m.value g h r w) v := by
  induction w generalizing t g h r with
  | nil =>
    rw [Mode.place,Mode.time,List.length_nil,Nat.mul_zero,Nat.add_zero]
    exact dock a p e
  | cons q w ih =>
    rw [Mode.code,program,List.append_assoc] at a
    obtain ⟨z,c⟩ := follow (j:=j) (n:=9) (packet q) _ a
    rw [packet_length] at z c
    rw [trimmed _ _ (by simp),e] at z
    obtain ⟨_,_,_,l,f⟩ := circuit g h r q p
    rw [Mode.place,Mode.time,List.length_cons,show t+10*(w.length+1)=t+10+10*w.length by omega]
    exact ih c l (by rw [z,f])

theorem connected (a : Reads x (j-1) t (m.code w v)) (p : Valid g h r)
    (e : trim (line x j t 9)=key g h r) :
    Ready x j t g h r w ∧
    Port (run x (m.time t w)) (m.place j t w) (m.value g h r w) v := by
  refine ⟨⟨?_,p,e⟩,transfer a p e⟩
  intro i l
  rw [Mode.code] at a
  rw [a _ (by rw [List.length_append];omega),List.getElem_append_left l]

def install (j : Int) (x : Row) (g h r : Bool) (m : Mode) (w : List Bool)
    (v : List Digit) := fit j x (m.code w v) (header g h r)

theorem chain (j : Int) (x : Row) (p : Valid g h r) (m : Mode) (w : List Bool)
    (v : List Digit) :
    let y := install j x g h r m w v
    Ready y j 0 g h r w ∧
    Port (run y (m.time 0 w)) (m.place j 0 w) (m.value g h r w) v := by
  dsimp only [install]
  apply connected _ p
  · have f := installed j x (m.code w v) (header g h r)
    rw [size] at f
    rw [driven,f,form]
  · have f := size g h r
    cases e : header g h r with
    | nil => rw [e] at f;contradiction
    | cons d s => exact operands _ _ _ _

@[simp] theorem size_code (m : Mode) (w : List Bool) (v : List Digit) :
    (m.code w v).length=10*w.length+5+m.suffix.length+v.length := by
  simp only [Mode.code,Mode.more,List.length_append,route_length,program_length,Nat.add_assoc]

theorem compact (j : Int) (x : Row) (g h r : Bool) (m : Mode) (w : List Bool)
    (v : List Digit) (i : Int) (l : i<j-2*↑(m.code w v).length ∨ j+18≤i) :
    install j x g h r m w v i=x i :=
  limits _ _ _ _ _ (by rw [size];omega)

end Rule30.LampStop.Borrow.Triple
