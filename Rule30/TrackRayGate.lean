import Rule30.TrackRayCore

namespace Rule30.TrackRay
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open TrackBeacon (Word clock)
set_option Elab.async false
set_option maxHeartbeats 400000
open TrackNeedle

def Gap (x : Row) (p : Int) (t : Nat) :=
  ∀i,p-↑t<i → i<p+↑t → x i=false

structure Contact (x : Row) (p : Int) (t : Nat) (a b : Bool) : Prop where
  width : 0<t
  left : x (p-t)=a
  right : x (p+t)=b
  blank : Gap x p t
  fromWest : run x (t-1) (p-1)=a
  guard : run x (t-1) p=false
  fromEast : run x (t-1) (p+1)=b
  read : run x t p=(a ^^ b)

variable {x : Row} {p : Int} {t : Nat} {a b : Bool}

theorem contact (l : 0<t) (f : Gap x p t) :
    Contact x p t (x (p-t)) (x (p+t)) := by
  cases t with
  | zero => omega
  | succ t =>
    have j := east (x:=x) (t:=t) (p:=p-↑(t+1:Nat)) (fun i a b => f _ a (by omega))
    have k := west (x:=x) (t:=t) (p:=p+↑(t+1:Nat)) (fun i a b => f _ (by omega) b)
    have m := east (x:=x) (t:=t) (p:=p-↑t) (fun i a b => f _ (by omega) (by omega))
    rw [show p-↑(t+1:Nat)+t=p-1 by omega] at j
    rw [show p+↑(t+1:Nat)-t=p+1 by omega] at k
    rw [Int.sub_add_cancel,f _ (by omega) (by omega)] at m
    refine ⟨l,rfl,rfl,f,j,m,k,?_⟩
    rw [run,step,j,m,k,localRule,Bool.false_or]

/-- Either entrance can be switched at the start of the flight.
The full exterior and even the other entrance are unconstrained. -/
theorem Contact.edit (f : Contact x p t a b) {y : Row}
    (e : ∀i,p-↑t<i → i<p+↑t → y i=x i) :
    Contact y p t (y (p-t)) (y (p+t)) :=
  contact f.width (fun i l z => (e i l z).trans (f.blank i l z))

end Rule30.TrackRay
