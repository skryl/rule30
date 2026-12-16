import Rule30.QueueDialHarpEdit

/-! Two consecutive real outputs can be changed independently. The receiver keeps both bits separate while continuing to test their conjunction in opposite polarities. -/
namespace Rule30.Penta.Dial.Harp
open Rule30.Two.Feedback
open Five (Live Held packet act eval)
open Print (stepBy)
open Routing Routing.Op
open Control hiding Word Live
set_option maxRecDepth 5200
set_option maxHeartbeats 260000
set_option Elab.async false
variable {x y : Row} {a b c : Bool} {u v w : List Bool}
open Packet Stride Plan.Packed
open Quint (pick)

def second (x : Row) (j : Nat) (d e : Bool) :=
  Quint.change (run (first x j d) 429) e (site (launch (j+1)))
def answer (x : Row) (j : Nat) (d e : Bool) (k : Nat) :=
  run (second x j d e) (39*k-(39*launch (j+1)+8)) (site k)
def answerPulse (x : Row) (j : Nat) (d e : Bool) (k : Nat) :=
  run (second x j d e) (39*k+8-(39*launch (j+1)+8)) (site k)
def twice (x : Row) (j : Nat) (d e : Bool) := revised (revised x j d) 0 e

theorem again (x : Row) (j : Nat) (d e : Bool) :
    first (revised x j d) 0 e=fun i => second x j d e (i-18*↑(slot (j+1))) := by
  funext i
  have p := shift x j d 86 i
  rw [first,second,show 39*launch 0+8=86 by decide,Quint.change,Quint.change]
  split
  · rw [Recurrent.toggle,Recurrent.toggle,p,site,site]
    unfold launch slot
    split <;> split <;> first | omega | rfl
  exact p

theorem combined (x : Row) (j : Nat) (d e : Bool) (t : Nat) (i : Int) :
    run (twice x j d e) t i=
      run (second x j d e) (343+t) (i-18*↑(slot (j+2))) := by
  rw [twice,shift,again,Recurrent.translate]
  unfold slot
  congr 1 <;> omega

theorem pairRun (h : Runs x a b) (j : Nat) (d e : Bool) :
    Runs (twice x j d e) (pick a b j ^^ d) (pick b a j ^^ e) :=
  revisedRun (revisedRun h j d) 0 e

theorem paired (x : Row) (j t : Nat) (d e : Bool) :
    answer x j d e (slot (j+2+t))=early (twice x j d e) (slot t) ∧
    answerPulse x j d e (slot (j+2+t))=late (twice x j d e) (slot t) := by
  rw [answer,answerPulse,early,late,combined,combined]
  unfold launch site slot
  constructor <;> congr 1 <;> omega

theorem independent (h : Runs x a b) (j k : Nat) (d e : Bool) (l : j+1<k) :
    answer x j d e (slot k)=(early x (slot k) ^^ if j%2=k%2 then d else e) := by
  let t := k-j-2
  have f : k=j+2+t := by unfold t;omega
  rw [f,(paired x j t d e).1,incoming (pairRun h j d e),incoming h]
  unfold pick
  split <;> split <;> split <;> split <;> first | rfl | omega

theorem joint (h : Runs x a b) (j k : Nat) (d e : Bool) (l : j+1<k) :
    answerPulse x j d e (slot k)=
      (answer x j d e (slot k) && !answer x j d e (slot (k+1))) := by
  let t := k-j-2
  have f : k=j+2+t := by unfold t;omega
  rw [f,(paired x j t d e).2,(paired x j t d e).1,Nat.add_assoc (j+2),
    (paired x j (t+1) d e).1,gate (pairRun h j d e)]

end Rule30.Penta.Dial.Harp
