import Rule30.RingRelease

/-! On carry 0 or 2 the nine bits x11yx11y0 toggle by x AND y.
Runs of 111 act as the identity, including at carry 1. They separate
x from y in the initial row, even after the delay transformation. -/
namespace Rule30.RingRelease
open RingScan Carry
set_option Elab.async false
set_option maxHeartbeats 1000000

structure Inputs where
  x : Bool
  y : Bool
  z : Bool
  deriving DecidableEq, Repr
abbrev Program := Nat → Inputs

def digit (q : Bool) : Carry := if q then hot else cold
def product (z : Inputs) := (z.x && z.y) ^^ z.z
def space (d : Nat) := List.replicate (3*d) true
def base (d : Nat) (z : Inputs) :=
  [z.x] ++ space d ++ [true,true,z.y] ++ space d ++
  [z.x] ++ space d ++ [true,true,z.y,false]
def packet (d : Nat) (z : Inputs) :=
  base d z ++ space d ++ [true,true,!z.z]
def width (d : Nat) := 14*d+14
def feed (q : Carry) (w : Word) := w.foldl Carry.next q

theorem measure (d : Nat) (z : Inputs) : span d (packet d z)=width d := by
  simp [span,packet,base,space,width];omega

theorem neutral (q : Carry) (d : Nat) : feed q (space d)=q := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [space,Nat.mul_succ,List.replicate_succ,List.replicate_succ,List.replicate_succ,feed,
      List.foldl_cons,List.foldl_cons,List.foldl_cons,
      show (((q.next true).next true).next true)=q by cases q <;> rfl]
    exact ih

theorem truth (d : Nat) (z : Inputs) (q : Bool) :
    feed (digit q) (packet d z)=digit (q ^^ product z) := by
  have r (x : Carry) : List.foldl Carry.next x (space d)=x := neutral x d
  simp only [packet,base,feed,List.foldl_append,r]
  rcases z with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;> cases q <;> rfl

theorem pass (x : Tape) (j : Nat) (w : Word) (e : ∀i<w.length,x (j+i)=tape w i) :
    state x (j+w.length)=feed (state x j) w := by
  induction w generalizing j with
  | nil => rfl
  | cons b w ih =>
    have h : x j=b := e 0 (by simp)
    have r : ∀i<w.length,x (j+1+i)=tape w i := by
      intro i l
      rw [show j+1+i=j+(i+1) by omega,e _ (by simp;omega),tape,List.getElem?_cons_succ]
      rfl
    rw [List.length_cons,show j+(w.length+1)=j+1+w.length by omega,ih _ r,state,h]
    rfl

theorem waitZero (x : Tape) (j : Nat) (q : Bool) (p : state x j=digit q)
    (n : Nat) (e : ∀i<n,x (j+i)=false) : state x (j+n)=digit q := by
  induction n with
  | zero => exact p
  | succ n ih =>
    rw [←Nat.add_assoc,state,ih (fun _ l => e _ (by omega)),e n (by omega)]
    cases q <;> rfl

theorem transfer (d : Nat) (z : Inputs) (q : Bool) (x : Tape) (j : Nat)
    (p : state x j=digit q)
    (e : ∀i<width d,x (j+i)=tape (packet d z) i) :
    state x (j+width d)=digit (q ^^ product z) := by
  let w := packet d z
  have h : width d=w.length+2*d+2 := (measure d z).symm
  have a := pass x j w (fun _ l => e _ (by omega))
  rw [p,truth] at a
  rw [h,Nat.add_assoc w.length,←Nat.add_assoc j w.length]
  apply waitZero _ _ _ a
  intro i l
  rw [Nat.add_assoc,e _ (by omega),tape,List.getElem?_eq_none (by unfold w at *;omega)]
  rfl

end Rule30.RingRelease
