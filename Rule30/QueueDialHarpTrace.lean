import Rule30.QueueDialHarpMedium

/-! The index k below always counts the same 39-tick blocks. At stage j the receiver is at k = 11j and the sender at k = 11j + 2. -/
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

def slot (j : Nat) := 11*j
def launch (j : Nat) := slot j+2
def site (k : Nat) : Int := -1-18*↑k
def early (x : Row) (k : Nat) := run x (39*k) (site k)
def late (x : Row) (k : Nat) := run x (39*k+8) (site k)
def other (x : Row) (k : Nat) := run x (39*k+7) (site k+1)
def aux (x : Row) (k : Nat) := run x (39*k) (site k+3)
def stage (x : Row) (j : Nat) := stepBy x (slot j)

theorem stages (h : Runs x a b) (j : Nat) : Runs (stage x j) (pick a b j) (pick b a j) := by
  induction j with
  | zero => rw [stage,slot,Nat.mul_zero,Print.initial];exact h
  | succ j ih =>
    have q (a b : Bool) : pick a b (j+1)=pick b a j := by
      unfold pick;split <;> split <;> first | rfl | omega
    have r := transfer ih false
    rw [notChanged,Bool.xor_false] at r
    rw [q a b,q b a,stage,slot,Nat.mul_succ,Print.split]
    exact r

theorem translate (x : Row) (j t : Nat) (i : Int) :
    run (stage x j) t i=run x (39*slot j+t) (i-18*↑(slot j)) := by
  unfold stage stepBy Recurrent.frame
  rw [Recurrent.translate,←run_add]
  congr 1 <;> omega

theorem trace (h : Runs x a b) (j : Nat) :
    let p := pick a b j
    let q := pick b a j
    early x (slot j)=p ∧ aux x (slot j)=(!(p ^^ q)) ∧
    late x (slot j)=(p && !q) ∧ other x (slot j)=(!(p && !q)) ∧
    late x (launch j)=p ∧ other x (launch j)=(!p) := by
  have t := status (stages h j)
  rw [translate,translate,translate,translate] at t
  have r (i : Int) : stage x j i=run x (39*slot j) (i-18*↑(slot j)) := by
    have f := translate x j 0 i
    rwa [run,Nat.add_zero] at f
  rw [r,r] at t
  dsimp only [early,late,site,launch,other,aux]
  rw [show -1-18*↑(slot j)+3=2-18*↑(slot j) by omega,
    show -1-18*↑(slot j)+1=0-18*↑(slot j) by omega,
    show 39*(slot j+2)+8=39*slot j+86 by omega,
    show 39*(slot j+2)+7=39*slot j+85 by omega,
    show -1-18*↑(slot j+2:Nat)+1= -36-18*↑(slot j) by omega,
    show -1-18*↑(slot j+2:Nat)= -37-18*↑(slot j) by omega]
  exact t

theorem incoming (h : Runs x a b) (j : Nat) : early x (slot j)=pick a b j := (trace h j).1
theorem outgoing (h : Runs x a b) (j : Nat) : late x (launch j)=pick a b j :=
  (trace h j).2.2.2.2.1
theorem gate (h : Runs x a b) (j : Nat) :
    late x (slot j)=(early x (slot j) && ! early x (slot (j+1))) := by
  have t : pick a b (j+1)=pick b a j := by
    unfold pick;split <;> split <;> first | rfl | omega
  rw [incoming h,incoming h,t]
  exact (trace h j).2.2.1

end Rule30.Penta.Dial.Harp
