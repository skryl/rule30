import Rule30.GridRevisitVisitQuadPulsePump

/-!
A generated carry can schedule the duration of the next register computation. Each bank of 8192 gain records buys one extra full operation only on the low path. At the next register boundary both paths see the same arbitrary unmodified program.
-/
namespace Rule30.Grid.Revisit.Visit
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Saturate
open TwentyThree.ArrayBit.Parallel.Ripple (history)
open Arithmetic (Unitriangular Transform)
set_option maxHeartbeats 13000000
set_option maxRecDepth 8000
set_option Elab.async false

namespace Quad.Pulse.Charge
open Field.Machine

def gains : Nat → Tape → Tape
  | 0,s => s
  | j+1,s => prefixTape Wake.gain (gains j s)
def bank (j : Nat) (s : Tape) := gains j (reserve (8*j) s)
def size (u : Nat) := 8192*u
def width (u : Nat) := 152*size u+56*5462
def spend (u : Nat) := 96*size u
def duration (u : Nat) (b : Bool) := 2+(if b then 0 else u)
def string (u : Nat) (s : Tape) := bank (size u) (Fixed.preload 5462 s)

variable {x s : Tape} {u n i j : Nat} {b : Bool}

theorem fuel (hn : 2≤n) (p : Running x n i b) (l : drop x n=gains j s) :
    Running x (n+152*j) (i+(8+(!b).toNat)*j) b ∧ drop x (n+152*j)=s := by
  induction j generalizing n i with
  | zero => simpa using And.intro p l
  | succ j ih =>
    have f := elapsed (Wake.gainWord b) hn p (s:=gains j s) l
    rw [show Field.width Wake.gain=152 from rfl] at f
    have e : drop x (n+152)=gains j s := Field.endStock (w:=Wake.gain) l
    rw [Nat.mul_succ,Nat.mul_succ,Nat.add_comm (152*j),←Nat.add_assoc,
      Nat.add_comm ((8+(!b).toNat)*j),←Nat.add_assoc]
    exact ih (by omega) f e

theorem balance (hn : 2≤n) (p : Running x n 0 b) (l : drop x n=bank j s) :
    Running (steps x (96*j)) (n+152*j) (if b then 0 else j) b ∧
    drop (steps x (96*j)) (n+152*j)=s := by
  obtain ⟨a,q⟩ := fuel (j:=j) hn p (s:=reserve (8*j) s) l
  rw [show 0+(8+(!b).toNat)*j=8*j+(if b then 0 else j) by cases b <;> simp <;> omega] at a
  rw [show 96*j=12*(8*j) by omega]
  refine ⟨a.delay,?_⟩
  have f : trace (steps x (12*(8*j))) (n+152*j) (12*(8*j))=stack (8*j) :=
    a.pulses.split.1
  rw [Repeat.before,f,q,reserve,Repeat.packed]

theorem reload (hn : 2≤n) (p : Running x n 0 b) (l : drop x n=string u s) :
    Running (steps x (spend u)) (n+width u) (count (duration u b)) b ∧
    drop (steps x (spend u)) (n+width u)=s := by
  obtain ⟨f,e⟩ := balance (j:=size u) hn p (s:=Fixed.preload 5462 s) l
  have z := Fixed.add3 5462 (by omega : 2≤n+152*size u) f e
  rw [spend,width,←Nat.add_assoc,
    show count (duration u b)=(if b then 0 else size u)+3*5462 by
      cases b <;> unfold duration count size <;> simp <;> omega]
  exact z

theorem different (u : Nat) : duration u false=duration u true+u := rfl

end Quad.Pulse.Charge

end Rule30.Grid.Revisit.Visit
