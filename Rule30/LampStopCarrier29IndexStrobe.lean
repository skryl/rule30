import Rule30.LampStopCarrier29IndexMove
import Rule30.LampStopCarrier29MeterBoard

/-! A fixed-time strobe on two stationary cells is zero until the selected memory entry, then one-hot. -/
namespace Rule30.LampStop.Carrier29.Index
open RingScan Carry
open Ruler (frame)
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel
open Grid.Revisit.Visit
open Quad.Pulse.Beat.Toggle (trit Shows)
open Quad.Pulse.Beat.Toggle.Meet

set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 2048

variable {x : Row} {n p t r k : Nat} {b : Bool} {u v : List Bool}

theorem match_slot (s : FieldAt x n b p) :
    ∃y,Slot y n b p ∧ ∀j≥ -↑(n+64:Nat),y j=x j := by
  let y : Row := fun j => if j≤-↑n then (word b p).testBit (-j-↑n).toNat else x j
  refine ⟨y,?_,?_⟩
  · intro i _
    rw [show y (-↑(n+i:Nat))=(word b p).testBit (-(-↑(n+i:Nat))-↑n:Int).toNat from
      if_pos (by omega)]
    rw [show (-(-↑(n+i:Nat))-↑n:Int).toNat=i by omega]
  intro j l
  by_cases h : j≤-↑n
  · let r := (-j-↑n:Int).toNat
    have e : -↑(n+r:Nat)=j := by unfold r;omega
    have a := s r (by unfold r;omega)
    rw [e,same_start b _ r (by unfold r;omega)] at a
    exact (if_pos h).trans a.symm
  exact if_neg h

theorem compute (s : FieldAt x n b p) (l : 2≤n)
    (a : Arrival x n p (t+29*k)) (op : Fan.Op) :
    frame x (t+Fan.age op) (Fan.site n op)=Fan.gate op (decide (k=0)) b := by
  obtain ⟨y,u,f⟩ := match_slot s
  have h : Arrival y n p (t+29*k) := Meter.same a (fun j m => f _ (by omega))
  have e := Fan.bounds op
  rw [←Ruler.same f _ _ (by unfold Fan.site;omega)]
  exact Fan.compute l u h op

def coordinate (t n : Nat) : Int := ↑t-↑n
def address (t n : Nat) (op : Fan.Op) : Int := coordinate t n+↑(Fan.age op)-↑(Fan.pos op)

theorem strobe (u : List Bool) (a : Arrival x n p (t+290*k)) (l : 2≤n)
    (s : Fields x n p (u++b::v)) (d : u.length≤k) (op : Fan.Op) :
    run x (t+1008*u.length+Fan.age op) (address t n op)=
      Fan.gate op (decide (u.length=k)) b := by
  obtain ⟨h,g,_⟩ := through u a l s
  rw [show t+290*k+718*u.length=t+1008*u.length+29*(10*(k-u.length)) by omega] at h
  have f := compute g (by omega) h op
  rw [Ruler.frame,Fan.site,show -↑(n+1008*u.length+Fan.pos op:Nat)+
          ↑(t+1008*u.length+Fan.age op)=address t n op by unfold address coordinate;omega,
      show decide (10*(k-u.length)=0)=decide (u.length=k) by
        by_cases h : u.length=k
        · simp [h]
        simp [h,show 10*(k-u.length)≠0 by omega]] at f
  exact f

def portRead (x : Row) (s : Int) (t : Nat) := (run x t (s-18),run x t (s-19))

def pair (g b : Bool) := (g && b,g && !b)

theorem pair_at (u : List Bool) (a : Arrival x n p (t+290*k)) (l : 2≤n)
    (s : Fields x n p (u++b::v)) (d : u.length≤k) :
    portRead x (coordinate t n) (t+1008*u.length+43)=pair (decide (u.length=k)) b := by
  have e (g b : Bool) : (Fan.gate 8 g b,Fan.gate 2 g b)=pair g b := by
    cases g <;> cases b <;> decide
  rw [portRead,←e,show coordinate t n-18=address t n 8 by
      rw [address,show Fan.age 8=43 by rfl,show Fan.pos 8=61 by rfl];omega,
    show coordinate t n-19=address t n 2 by
      rw [address,show Fan.age 2=43 by rfl,show Fan.pos 2=62 by rfl];omega]
  exact Prod.ext (strobe u a l s d 8) (strobe u a l s d 2)

end Rule30.LampStop.Carrier29.Index
