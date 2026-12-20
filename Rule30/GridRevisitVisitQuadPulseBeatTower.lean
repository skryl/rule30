import Rule30.GridRevisitVisitQuadPulseBeatSiblings

/-!
An arbitrary number of simultaneous pulse counts on one unedited row. The lengths have large prescribed separations. Independent writes below are counterfactual checks only.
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

namespace Quad.Pulse.Beat.Toggle
open Ruler (frame)

def size (m : Nat) : Nat → Nat
  | 0 => m
  | j+1 => lapse (size m j) 1+size m j

def Simultaneous (x : Row) (m k : Nat) (b : Bool) :=
  ∀j≤k, Status x (size m j) b

variable {m k j u v : Nat} {b : Bool}

theorem spacing (m j : Nat) : 2*size m j<size m (j+1) := by
  have e := larger (size m j) (k:=1) (by omega)
  rw [size];omega

theorem ordered (m : Nat) (l : j≤k) : size m j≤size m k := by
  induction k with
  | zero => rw [show j=0 by omega];exact Nat.le_refl _
  | succ k ih =>
    by_cases e : j=k+1
    · rw [e];exact Nat.le_refl _
    have a := ih (by omega)
    have f := spacing m k
    omega

theorem bound (m k : Nat) : m≤size m k := ordered m (Nat.zero_le k)

theorem distinct (m : Nat) (l : j<k) : 2*size m j<size m k :=
  Nat.lt_of_lt_of_le (spacing m j) (ordered m l)

theorem expand (l : u≤v) (k : Nat) :
    lapse v 1+lapse u k=lapse u (2^(152*(v-u))+k) := by
  rw [lapse,lapse,lapse,Nat.mul_add,←Nat.pow_add,
    show 152*u+152*(v-u)=152*v by omega,Nat.mul_one,Nat.mul_add]

theorem aligned (m : Nat) (l : j≤k) : ∃p,size m k=lapse (size m j) p+size m j := by
  induction k with
  | zero =>
    rw [show j=0 by omega]
    exact ⟨0,by simp [lapse]⟩
  | succ k ih =>
    by_cases e : j=k+1
    · rw [e];exact ⟨0,by simp [lapse]⟩
    have le : j≤k := by omega
    obtain ⟨p,u⟩ := ih le
    refine ⟨2^(152*(size m k-size m j))+p,?_⟩
    rw [size,←expand (ordered m le),Nat.add_assoc,←u]

theorem simultaneous (m k : Nat) (b : Bool) :
    Simultaneous (frame (runFrom b) (96*size m k)) m k b := by
  intro j l
  obtain ⟨p,e⟩ := aligned m l
  rw [e,Nat.mul_add,←date,Ruler.add]
  exact (all b (size m j) p).2.1

theorem readings (m k : Nat) (l : 0<m) (j : Nat) (u : j≤k) :
    let t := 96*size m k+8
    Rule30.run (runFrom false) t (↑t+2-↑(port (size m j)))=true := by
  have h := (simultaneous m k false j u).raw (Nat.lt_of_lt_of_le l (bound m j))
  rw [←Ruler.add,Ruler.frame,show (2:Int)-↑(port (size m j))+↑(96*size m k+8:Nat)=
    ↑(96*size m k+8:Nat)+2-↑(port (size m j)) by omega] at h
  exact h

theorem fresh (m k : Nat) (b z : Bool) :
    let y := frame (runFrom b) (96*(size m k-m))
    let w := frame (assign y z) (96*m)
    Status w m z ∧ ∀j,0<j → j≤k → Status w (size m j) b := by
  obtain ⟨p,e⟩ := aligned m (Nat.zero_le k)
  change size m k=lapse m p+m at e
  rw [e,Nat.add_sub_cancel,←date]
  refine ⟨(all b m p).2.2 z,?_⟩
  intro j l u
  have a := simultaneous m k b j u
  rw [e,Nat.mul_add,←date,Ruler.add] at a
  exact a.separated (fun _ r => (if_neg (by omega)).symm) (distinct m l)

end Quad.Pulse.Beat.Toggle

end Rule30.Grid.Revisit.Visit
