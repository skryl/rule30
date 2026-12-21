import Rule30.TrackSpoolSpindlePortalShadeHalfPin

/-!
A raw remainder cell and a raw quotient digit at the same cut.
A third tick uses both without any intermediate reading. The
surviving stream already carries the halved count in 30-tick units.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 8200
set_option maxHeartbeats 4800000

namespace Shade
variable {x s : Tape} {n i : Nat} {a b c : Bool}

def data (b c : Bool) (s : Tape) : Tape := fun k=>
  if k=0 then b else if k=1 then c else s (k-2)
def base (i : Nat) := 60+30*(i/2)
def digit (i : Nat) (c : Bool) := c ^^ odd (i/2)
def result (i : Nat) (b c : Bool) := !(digit i c ^^ (odd i && b))

theorem view (l : 2≤n) (h : Primed x n pulse (15*i) (Turn.lead a))
    (d : drop x n=load false (data b c s)) :
    Future (steps x 60) (n+90) (half i false b) ∧
    steps x (base i) (n+89)=b ∧ steps x (base i) (n+90)=digit i c ∧
    steps x (base i+1) (n+87)=odd i ∧ steps x (base i+1) (n+88)=false ∧
    steps x (base i+3) (n+89)=(b ^^ odd i) ∧
    steps x (base i+3) (n+90)=result i b c := by
  obtain ⟨w,_⟩ := Stage.unpack d
  have p := (split (issue l w h)).2
  have g := (forward l h d).2
  have v : steps x 60 (n+89)=b := congrFun g 0
  have u : steps x 60 (n+90)=c := congrFun g 1
  have r := divides p
  rw [v] at r
  obtain ⟨e,f,t⟩ := loaded p
  rw [v,←steps_add] at f
  rw [u,←steps_add] at t
  rw [←steps_add] at e
  obtain ⟨m,y,z⟩ := internal e
  rw [f,←steps_add] at y
  rw [t,f,←steps_add] at z
  rw [←steps_add,show n+89=n+87+2 by omega,Growth.decode] at m
  have q : ∀e b c : Bool,Growth.triple b c=(if e then warm else cold) →
      b=e ∧ c=false := by decide
  have a' := q _ _ _ m
  exact ⟨r,f,t,a'.1,a'.2,y,z⟩

theorem raw (l : 2≤n) (h : Primed x n pulse (15*i) (Turn.lead a))
    (d : drop x n=load false (data b c s)) :
    let atRay := fun t j : Nat=>Rule30.run (RingScan.row x) t (↑t-↑(n+j:Nat))
    atRay (base i) 89=b ∧ atRay (base i) 90=digit i c ∧
    atRay (base i+1) 87=odd i ∧ atRay (base i+1) 88=false ∧
    atRay (base i+3) 89=(b ^^ odd i) ∧ atRay (base i+3) 90=result i b c := by
  have e (t j : Nat) : Rule30.run (RingScan.row x) t (↑t-↑(n+j:Nat))=steps x t (n+j) := by
    rw [←run_eq,atTime,Cascade.frame]
    congr 1;omega
  simp only [e]
  exact (view l h d).2

end Shade

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
