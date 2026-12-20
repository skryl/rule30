import Rule30.GridRevisitVisitQuadPulseBeat

/-!
A standard marker is generated for every active visit before the final zero report. During a visit the whole clock acts on the next operand. Each action is autonomous with no resets.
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

namespace Quad.Pulse.Beat
open Twin.Stage

def Boot (p : Mode) (x : Tape) (n i : Nat) := Running x n (8*i) false ∧ Header p x n
def whenAt (p : Mode) (j : Nat) := 96*j+wait p
def block (p : Mode) (s : Tape) :=
  Rec.concat (word p).testBit (width p) (Repeat.unscan (lead p) s)
def update (p : Mode) (s : Tape) := fillTrace (cycle p).reverse s

variable {x s : Tape} {n i j : Nat} {p : Mode}

theorem length (p : Mode) : (cycle p).length=96 := by cases p <;> rfl

theorem Boot.advance (hn : 2≤n) (a : Boot p x n (i+1)) :
    Boot p (steps x 96) n i ∧ Future x (n+width p) (front p) := by
  obtain ⟨f,h⟩ := a
  rw [Nat.mul_succ,Nat.add_comm] at f
  have v := step hn f h
  exact ⟨⟨f.delay,v.1⟩,v.2⟩

theorem Boot.visit (hn : 2≤n) (a : Boot p x n i) (l : j≤i) :
    Boot p (steps x (96*j)) n (i-j) := by
  induction j with
  | zero => simpa using a
  | succ j ih =>
    have v := ih (by omega)
    rw [show i-j=(i-(j+1))+1 by omega] at v
    rw [Nat.mul_succ,steps_add]
    exact (v.advance hn).1

theorem Boot.read (hn : 2≤n) (a : Boot p x n i) (l : j≤i) :
    Running (steps x (96*j+wait p)) (n+width p) 0 (emit p (j==i)) := by
  have v := a.visit hn l
  have f := (start hn v.1 v.2).2
  rw [steps_add,show (j==i)=(8*(i-j)==0) by apply Bool.eq_iff_iff.mpr;rw [beq_iff_eq,beq_iff_eq];omega]
  exact f

theorem Boot.period (hn : 2≤n) (a : Boot p x n (i+1)) :
    Future (steps x (wait p)) (n+width p) (cycle p) := by
  obtain ⟨u,f⟩ := a.advance hn
  have h : Future (steps x (front p).length) (n+width p) (lead p).reverse := by
    rw [show (front p).length=96 by cases p <;> rfl,Future,List.reverse_reverse,List.length_reverse]
    exact (start hn u.1 u.2).1
  have y := f.join h
  rw [show front p ++ (lead p).reverse=(lead p).reverse ++ cycle p by cases p <;> rfl] at y
  exact (Live.split y).2

theorem Boot.next (hn : 2≤n) (a : Boot p x n i) (l : j<i) :
    Future (steps x (96*j+wait p)) (n+width p) (cycle p) := by
  have v := a.visit hn (j:=j) (by omega)
  rw [show i-j=(i-j-1)+1 by omega] at v
  rw [steps_add]
  exact v.period hn

theorem Boot.runs (hn : 2≤n) (a : Boot p x n i) (d : drop x n=block p s) (l : j≤i) :
    drop (steps x (96*j+wait p)) (n+width p)=Arithmetic.iterate (update p) j s := by
  induction j with
  | zero =>
    rw [Nat.mul_zero,Nat.zero_add,Repeat.before,(start hn a.1 a.2).1,Rec.split,d,block,
      Rec.tail,Repeat.packed];rfl
  | succ j ih =>
    have u := a.next hn (j:=j) (by omega)
    rw [Future,length] at u
    rw [show 96*(j+1)+wait p=96*j+wait p+96 by omega,steps_add,Repeat.before,u,ih (by omega)]
    rfl

theorem loaded (p : Mode) (i : Nat) (s : Tape) :
    let y := Field.Machine.Fixed.load (8*i) false (block p s)
    let n := 16+56*(8*i)
    Boot p y n i ∧ drop y n=block p s := by
  obtain ⟨a,d⟩ := Field.Machine.Fixed.launch (8*i) false (block p s)
  exact ⟨⟨a,fun j l => (congrFun d j).trans (if_pos l)⟩,d⟩

end Quad.Pulse.Beat

end Rule30.Grid.Revisit.Visit
