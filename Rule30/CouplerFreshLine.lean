import Rule30.CouplerFreshCut

/-! Each installed turn uses a true age comparison and restores a
live input for the next turn at a strictly later time. -/
namespace Rule30.Coupler.Fresh
open Center.Reverse (word)
open MovingReel.March
open ForwardLoom.Braid (view view_run)
open Echo (Has West Segment Runs route)
open Duo (live)
open Triple (passes)
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000
set_option Elab.async false

variable {x y z p q : Row} {i j : Int} {w m n k r s t u : Nat} {a b c d e f v h : Bool}
open Archive (frame Ready alive TraceAt retained horizon)
open Archive.Socket (Shared mount warm started span fork)
open Quick.Seven.Library.Steer.Back (repair)

open Archive.Pickup (Belt turn)
open Archive (budget distinct inside advanceBy)

variable {α β γ δ : Bool} {o l : Nat}

variable {op : Op} {D : Data}

def elapsed (n t : Nat) := 52*n+t+241
def shift (n : Nat) := 26*n+162

def Hit (x : Row) (D : Data) (op : Op) (n t : Nat) :=
  Range op n t ∧ (∀k≤n,Is (atAge x k) D) ∧ Against (atAge x n) op D n t

theorem Hit.copy (h : Hit x D op n t) (l : Near x y (elapsed n t+shift n)) :
    Hit y D op n t := by
  unfold elapsed shift at l
  refine ⟨h.1,?_,h.2.2.copy (l.kept (by omega))⟩
  intro k g
  exact Near.record (fun i d=>(l.kept (k:=k) (o:=0) (by omega) i d).symm) (h.2.1 k g)

theorem Hit.value (h : Hit x D op n t) :
    Read (atAge x n) op t op.value := by
  obtain ⟨_,_,_,_,_,_,_,q⟩ := h.2.2
  exact q.2.2.1

theorem Hit.other (h : Hit x D op n t) :
    ∃m y,n≠m ∧ op.minimum≤m ∧ m≤op.minimum+2^op.width ∧
      (∀k≤m,Is (atAge y k) D) ∧ Test (atAge x n) op t (atAge y m) := by
  obtain ⟨z,m,a,l,u,v,_,q⟩ := h.2.2
  have g : Near (mount (atAge x n) (atAge z m)) (atAge z m) 0 :=
    fun _ d=>if_neg (by omega)
  obtain ⟨y,_,r,w⟩ := generated a g
  exact ⟨m,y,l,u,v,w,by rw [r];exact q⟩

theorem finishAt (x : Row) (n t : Nat) :
    aim x (elapsed n t) (shift n)=mark (atAge x n) t := by
  funext j
  rw [hold,mark,aim,aim,view,view,view_run,view,←run_add]
  unfold elapsed shift
  congr 1 <;> omega

theorem stage (h : Active x D) (op : Op) :
    ∃n t y, Near y x 0 ∧ Hit y D op n t ∧
      Active (aim y (elapsed n t) (shift n)) (op.out op.value) := by
  obtain ⟨n,t,z,f,g,r,b⟩ := paired h op
  obtain ⟨y,a,c,w⟩ := generated h r
  exact ⟨n,t,y,a,⟨f,w,by rw [c];exact g⟩,by rw [finishAt,c];exact b⟩

theorem later (x : Row) (T S u v : Nat) :
    aim x (T+u) (S+v)=aim (aim x T S) u v := by
  funext j
  rw [aim,aim,aim,view,view,view_run,view,←run_add]
  congr 1
  omega

structure State where
  row : Row
  data : Data
  tick : Nat
  offset : Nat
  active : Active (aim row tick offset) data

def State.bound (s : State) := s.tick+s.offset

def Event (x : Row) (s z : State) (op : Op) :=
  ∃n t,z.tick=s.tick+elapsed n t ∧ z.offset=s.offset+shift n ∧
    Hit (aim x s.tick s.offset) s.data op n t

def Follows (s z : State) (op : Op) :=
  Near z.row s.row s.bound ∧ z.data=op.out op.value ∧ Event z.row s z op

variable {A B : State}

theorem Event.copy (e : Event x A B op) (l : Near x y B.bound) : Event y A B op := by
  obtain ⟨n,t,f,g,h⟩ := e
  refine ⟨n,t,f,g,h.copy (l.atCut ?_)⟩
  unfold State.bound
  omega

theorem Event.grow (e : Event x A B op) :
    A.tick+241≤B.tick ∧ A.offset+162≤B.offset ∧ A.bound+403≤B.bound := by
  obtain ⟨n,t,f,g,_⟩ := e
  unfold State.bound elapsed shift at *
  omega

theorem step (A : State) (op : Op) : ∃B,Follows A B op := by
  obtain ⟨n,t,y,m,h,u⟩ := stage A.active op
  have e := aimed m
  let z := fit A.row y A.tick A.offset
  have l : Active (aim z (A.tick+elapsed n t) (A.offset+shift n)) (op.out op.value) := by
    rw [later,show aim z A.tick A.offset=y from e.1]
    exact u
  let B : State := ⟨z,op.out op.value,A.tick+elapsed n t,A.offset+shift n,l⟩
  refine ⟨B,fun i g=>e.2 i (by unfold State.bound at g;omega),rfl,n,t,rfl,rfl,?_⟩
  change Hit (aim z A.tick A.offset) A.data op n t
  rw [show aim z A.tick A.offset=y from e.1]
  exact h

end Rule30.Coupler.Fresh
