import Rule30.GridRevisitVisitDispatchStock

/-!
An intrinsic conditional arithmetic operation recurring forever on one orbit. The generated word appears before its argument has travelled through the socket. No controller or scheduled edit supplies the argument.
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

namespace Dispatch

variable {x : Tape} {a t n i r j k : Nat} {s : Bool}

private theorem trit {u : Trace} (h : Future x (n+2) u) (r : Nat) (l : r<u.length) :
    triple (steps x r n) (steps x r (n+1))=u[r] := by
  induction u generalizing x r with
  | nil => simp at l
  | cons c u ih =>
    obtain ⟨e,f⟩ := future_cons.mp h
    cases r with
    | zero => rw [Growth.decode] at e;exact e
    | succ r =>
      rw [show steps x (r+1)=steps (push x) r by
        rw [Nat.add_comm,steps_add];rfl,List.getElem_cons_succ]
      exact ih f _ (by simpa using l)

structure Operation (a j k : Nat) (s : Bool) : Prop where
  argument : strip a (time j+10) 13=s
  launcher : ∀r<17,strip a (time j+10) (14+r)=(Socket.code .direct).testBit r
  marker : ∀r (l : r<(Socket.data s).length),
    triple (strip a (time j+10+r) 29) (strip a (time j+10+r) 30)=(Socket.data s)[r]
  enable : strip a (time j+20) 31=(!s)
  low : strip a (time j+20) 33=odd k
  high : strip a (time j+21) 35=odd (k/2)
  lowOut : strip a (time j+20) 34=(!odd (k+(!s).toNat))
  highOut : strip a (time j+23) 35=odd ((k+(!s).toNat)/2)
  selector : strip a (time j+23) 31=s

theorem operation (h : a+17+j=sum s k) : Operation a j k s := by
  let i := time j+23
  have e := ordinary h (by unfold i time;omega : j≤i)
  let y := steps (input i a 3 true) (time j+10)
  let n := port i
  have p (d : Nat) (l : d≤13) (z : Nat) :
      strip a (time j+10+d) z=steps y d (n+z) := by
    rw [limit a i _ (by unfold i;omega),steps_add _ (time j+10)]
    rfl
  obtain ⟨r,b,d⟩ := e.read
  obtain ⟨u,_,_,_,w⟩ := e.carry
  obtain ⟨v,m⟩ := arithmetic k s
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact (p 0 (by decide) 13).trans e.1
  · intro z l
    rw [show time j+10=time j+10+0 from rfl,p _ (by decide),←Nat.add_assoc]
    exact e.2.1 z l
  · intro z l
    have len : (Socket.data s).length=13 := by cases s <;> rfl
    rw [p _ (by omega),p _ (by omega)]
    exact trit (x:=y) (n:=n+29) e.transfer z l
  · exact (p 10 (by decide) 31).trans r
  · exact (p 10 (by decide) 33).trans b
  · exact (p 11 (by decide) 35).trans d
  · rw [v,Bool.not_not]
    exact (p 10 (by decide) 34).trans u
  · rw [m]
    exact (p 13 (by decide) 35).trans w
  · exact (p 13 (by decide) 31).trans e.selector

theorem successive (h : a+17+j=sum true k) :
    Operation a j k true ∧ Operation a (j+2103) k false ∧
      Operation a (j+8192) (k+1) true := by
  refine ⟨operation h,operation ?_,operation ?_⟩ <;>
    simp only [sum,which,if_false,if_true,Bool.false_eq_true] at * <;> omega

def visit (a k : Nat) := sum true k-(a+17)

theorem forever (a k : Nat) (l : a+17≤sum true k) (m : Nat) :
    let j := visit a k+8192*m
    Operation a j (k+m) true ∧ Operation a (j+2103) (k+m) false ∧
      Operation a (j+8192) (k+m+1) true := by
  apply successive
  unfold visit sum at *
  omega

end Dispatch

end Rule30.Grid.Revisit.Visit
