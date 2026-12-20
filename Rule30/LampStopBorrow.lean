import Rule30.PacketRay
import Rule30.HiddenTileRelayPulse

/-!
A serial binary decrement along neighboring left-moving diagonals.
Each little-endian bit q supplies two digits (0,q) and (q,q).
The first tick writes the difference. The second normalizes the
outgoing borrow, ready for exactly the same gate on the next bit.
-/
namespace Rule30.LampStop.Borrow
open Diagonal (Digit send)
open Diagonal.Packets (readAt)

def carry (g q : Bool) := g && !q
def first (g q : Bool) : Digit := (q || g,q ^^ g)
def pair (b : Bool) : Digit := (b,b)

def program : List Bool → List Digit
  | [] => []
  | q::w => (false,q)::(q,q)::program w

def body : Bool → List Bool → List Digit
  | _,[] => []
  | g,q::w => first g q::pair (carry g q)::body (carry g q) w

def emit (g : Bool) (w : List Bool) := (g,false)::body g w

def result : Bool → List Bool → List Bool
  | _,[] => []
  | g,q::w => (q ^^ g)::result (carry g q) w

def last : Bool → List Bool → Bool
  | g,[] => g
  | g,q::w => last (carry g q) w

def flow : Digit → List Digit → List Digit
  | _,[] => []
  | s,h::w => send h s::flow (send h s) w

def Reads (x : Row) (i : Int) (t : Nat) (v : List Digit) :=
  ∀n (l : n<v.length), readAt x i (t+n)=v[n]

theorem localStep (x : Row) (j : Int) (t : Nat) :
    readAt x (j+1) (t+1)=send (readAt x (j-1) t) (readAt x (j+1) t) := by
  simp only [readAt,run,Rule30.step,send]
  congr 3 <;> omega

theorem step (g y q : Bool) (h : y=true → g=true) :
    send (false,q) (g,y)=first g q ∧
    send (q,q) (first g q)=pair (carry g q) := by
  cases g <;> cases y <;> cases q <;> first | exact ⟨rfl,rfl⟩ | contradiction

@[simp] theorem program_length (w : List Bool) : (program w).length=2*w.length := by
  induction w with
  | nil => rfl
  | cons q w ih => rw [program,List.length_cons,List.length_cons,List.length_cons,ih];omega

@[simp] theorem body_length (g : Bool) (w : List Bool) : (body g w).length=2*w.length := by
  induction w generalizing g with
  | nil => rfl
  | cons q w ih => rw [body,List.length_cons,List.length_cons,List.length_cons,ih];omega

@[simp] theorem emit_length (g : Bool) (w : List Bool) :
    (emit g w).length=2*w.length+1 := by simp [emit]

@[simp] theorem result_length (g : Bool) (w : List Bool) :
    (result g w).length=w.length := by
  induction w generalizing g with
  | nil => rfl
  | cons q w ih => rw [result,List.length_cons,ih,List.length_cons]

theorem serial (g y : Bool) (h : y=true → g=true) (w : List Bool) :
    flow (g,y) (program w)=body g w := by
  induction w generalizing g y with
  | nil => rfl
  | cons q w ih =>
    obtain ⟨a,b⟩ := step g y q h
    rw [program,flow,a,flow,b,body,pair,ih _ _ (fun e => e)]

variable {x : Row} {j : Int} {t : Nat} {g y : Bool} {w : List Bool}

theorem transmit {q : Digit} {v : List Digit}
    (a : Reads x (j-1) t v) (b : readAt x (j+1) t=q) :
    Reads x (j+1) t (q::flow q v) := by
  induction v generalizing q t with
  | nil =>
    intro n l
    rw [flow,List.length_cons,List.length_nil] at l
    have e : n=0 := by omega
    subst n;exact b
  | cons z v ih =>
    have r : Reads x (j-1) (t+1) v := by
      intro n l
      rw [show t+1+n=t+(n+1) by omega,a _ (by simp [l]),List.getElem_cons_succ]
    have s : readAt x (j+1) (t+1)=send z q := by
      rw [localStep,b]
      exact congrArg (fun u => send u q) (a 0 (by simp))
    have f := ih r s
    rw [flow]
    intro n l
    cases n with
    | zero => exact b
    | succ n =>
      rw [List.getElem_cons_succ,show t+(n+1)=t+1+n by omega]
      exact f n (by simpa using l)

theorem execute (a : Reads x (j-1) t (program w))
    (b : readAt x (j+1) t=(g,y)) (l : y=true → g=true) :
    Reads x (j+1) t ((g,y)::body g w) := by
  rw [←serial g y l w]
  exact transmit a b

end Rule30.LampStop.Borrow
