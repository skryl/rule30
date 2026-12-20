import Rule30.BobbinRelayRailCountPlate

/-!
An unbounded unary count in vertical profiles. No assumption occurs
below the marker. Each 36-ray plate advances two scan depths and
adds one seven-trit pulse to the count. Removing a pulse uses seven
scans at the same cut.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Counter
open RingScan Carry Shadow.Control
set_option Elab.async false

def rest : Nat → Trace
  | 0 => lastIn
  | k+1 => loopIn ++ rest k

def mark (k : Nat) := pair ++ rest k
def length (k : Nat) := 7*k+8

theorem zero : mark 0=pulse ++ [hot] := rfl
theorem more (k : Nat) : mark (k+1)=pulse ++ mark k := rfl

def Holds (x : Tape) (n k : Nat) := trace x n (length k)=mark k

structure Ready (x : Tape) (n k : Nat) (s : Tape) : Prop where
  profile : Holds x n k
  tail : drop x n=s

variable {x s : Tape} {n k : Nat}

theorem size (x : Tape) (n k : Nat) : (trace x n k).length=k := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => rw [trace,List.length_cons,ih]

theorem lift (w : Window x n 36 plate) (h : trace x n (7*k+6)=rest k) :
    Holds x (n+36) (k+1) := by
  induction k generalizing x with
  | zero =>
    have a : trace x n 6=lastIn := h
    have b := w.cycle a endTable.2
    have t := w.sweep a
    rw [endTable.1] at t
    exact (join x (n+36) 6 9).trans (by rw [t,finish b];rfl)
  | succ k ih =>
    rw [show 7*(k+1)+6=7+(7*k+6) by omega,join,rest] at h
    obtain ⟨a,b⟩ := List.append_inj h (size x n 7)
    have p := (w.sweep a).trans loopTable.1
    have t := ih (w.cycle a loopTable.2) b
    rw [Holds,more,show length (k+1+1)=7+length (k+1) by unfold length;omega,join,p,t]

def up (s : Tape) := fillTrace pair (Rec.concat plate 36 s)
def down (s : Tape) := fillTrace pulse s

theorem increase (h : Ready x n k (up s)) :
    Ready (passes x 2) (n+36) (k+1) s := by
  have t := h.profile
  rw [Holds,show length k=2+(7*k+6) by unfold length;omega,join,mark] at t
  have a := List.append_inj t (size x n 2)
  have e := restore pair a.1 (s:=Rec.concat plate 36 s) h.tail
  have w : Window (passes x 2) n 36 plate :=
    fun i l => (congrFun e i).trans (if_pos l)
  refine ⟨lift w a.2,?_⟩
  rw [Rec.split,e,Rec.tail]

theorem decrease (h : Ready x n (k+1) (down s)) :
    Ready (passes x 7) n k s := by
  have t := h.profile
  rw [Holds,show length (k+1)=7+length k by unfold length;omega,join,more] at t
  obtain ⟨a,b⟩ := List.append_inj t (size x n 7)
  exact ⟨b,restore pulse a h.tail⟩

def init (s : Tape) := Rec.concat (0x31 : Nat).testBit 7 s

theorem start (s : Tape) : Ready (init s) 7 0 s := by
  have a : walk (List.replicate 8 cold) (0x31 : Nat).testBit 7=mark 0 := by decide +kernel
  exact ⟨(launch (x:=init s) (n:=7) (fun _ l => if_pos l) 8).trans a,Rec.tail _ _ _⟩

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Counter
