import Rule30.TwoReachMonitorGuard

/-!
The extension from Wide is reached without initialization by a low
command and one subsequent slot. Thereafter it is forced by the old
five-state register and the previous command. In particular no sixth
advice input is needed to monitor the wider region.
-/
namespace Rule30.Two.Reach.Monitor
open Feedback.Five
open Recurrent Packet
variable {α : Type}

namespace Tape
variable (t : Tape α)

def slice (x : α) (k : Nat) := frame (t.row x) (3*k)

theorem live (x : α) (k : Nat) :
    ∃ y, Held (t.slice x k) (slot (t.input x k) y) (t.packetAt x k) := by
  have h := First.Dense.next (First.Dense.visit (t.input x) (t.seed x) k).2
  have e : First.Dense.drop (t.input x) k 0=t.input x k := rfl
  rw [e] at h
  exact ⟨_,h⟩

theorem next_slice (x : α) (k : Nat) : t.slice x (k+1)=frame (t.slice x k) 3 := by
  rw [slice,slice,Nat.mul_succ,frame_add]

theorem next_state (x : α) (k : Nat) :
    t.packetAt x (k+1)=act (t.input x k) (t.packetAt x k) :=
  Barrington.Edits.step_reg _ _ _

theorem extended (x : α) (a : Nat) (z : t.input x a=false) (k : Nat) (l : a+2≤k) :
    Has (t.slice x k) 0 11 (Wide.word (t.input x (k-1)) (t.packetAt x k)) := by
  have base :
      Has (t.slice x (a+2)) 0 11 (Wide.word (t.input x (a+1)) (t.packetAt x (a+2))) := by
    obtain ⟨_,h⟩ := t.live x a
    obtain ⟨_,g⟩ := t.live x (a+1)
    rw [z] at h
    rw [t.next_slice,t.next_state,z] at g
    rw [show a+2=a+1+1 by omega,t.next_slice,t.next_slice,t.next_state,t.next_state,z]
    exact Wide.enter h g
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases f : a+2=k+1
    · rw [← f,show a+2-1=a+1 by omega];exact base
    obtain ⟨_,h⟩ := t.live x k
    rw [t.next_slice,t.next_state,Nat.succ_sub_one]
    exact Wide.advance h (ih (by omega))

theorem remembered (x : α) (a : Nat) (z : t.input x a=false) (k : Nat)
    (l : a+2≤k) (e : t.packetAt x k=2) :
    run (t.row x) (39*k) (10-18*(k:Int))=(!t.input x (k-1)) := by
  have h := t.extended x a z k l
  rw [e] at h
  have g := (h 10 (by decide)).symm
  rw [Wide.memory,slice,frame,show 13*(3*k)=39*k by omega,
      show 0+↑(10:Nat)-6*↑(3*k:Nat)=10-18*(k:Int) by omega] at g
  exact g

theorem wider {delay : Nat} (positive : 0<delay) (ready : ∀ x, ∃ a, a+2≤t.cutoff x+delay ∧ t.input x a=false) :
    t.Width delay 9 := by
  intro x y k l h e j hj i hi
  obtain ⟨a,v,r⟩ := ready x
  obtain ⟨b,u,d⟩ := ready y
  have g := t.extended x a r k (by omega)
  have f := t.extended y b d k (by omega)
  obtain ⟨_,p⟩ := t.live x k
  have same : t.input x (k-1)=t.input y (k-1) := by
    exact t.tail x y (k-1) (by omega) (by omega)
  apply Wide.forced p g _ j hj i hi
  intro m mhi
  by_cases neg : m<0
  · have q := congrFun (t.window (x:=x) (y:=y) (by omega) (by omega) e) m
    rwa [view,view,if_pos (by omega),if_pos (by omega)] at q
  rw [← e,← same] at f
  have q := (g m.toNat (by omega)).symm.trans (f m.toNat (by omega))
  rw [show (0:Int)+↑m.toNat=m by omega] at q
  exact q

end Tape

theorem second_low (f : Serial.Input) : expand f 1=false := by
  rw [within f (n:=1) (by decide +kernel)]
  rfl

theorem Separated.wider (l : Separated α) : l.tape.Width 3 9 :=
  l.tape.wider (by decide) fun x => ⟨1,by omega,second_low (l.input x)⟩

end Rule30.Two.Reach.Monitor
