import Rule30.GridRevisitVisitThreeLocal

/-!
The whole eastern approach can be replaced by a period-20 half-line. A 12-phase table checks it directly on ordinary Rule 30 cells. It gives the same effective drive as the aligned clock.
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

namespace Three
open Ruler (frame)

def wheel : Nat := 0xb436847c57b906921f8ede4f3a5b2cda2d015d1f1a6e4e38873cf79cb296
def phaseBit (t j : Nat) : Bool := wheel.testBit (20*(t%12)+j%20)
def wind (t : Nat) (z : Int) := phaseBit t (z-1).toNat
def western (x : Row) : Tape := fun j => x (-↑j)
def East (x : Row) (k : Nat) := ∀z : Int,0<z → x z=wind k z

variable {x : Row} {k a : Nat}

theorem phaseNext (t j : Nat) :
    phaseBit (t+1) j=(phaseBit t j ^^ (phaseBit t (j+1) || phaseBit t (j+2))) := by
  have a : ∀t : Fin 12,∀j : Fin 20,phaseBit (t.val+1) j=
      (phaseBit t j ^^ (phaseBit t (j.val+1) || phaseBit t (j.val+2))) := by
    decide +kernel
  have f := a ⟨t%12,by omega⟩ ⟨j%20,by omega⟩
  simpa only [phaseBit,Nat.mod_mod,show (t%12+1)%12=(t+1)%12 by omega,
    show (j%20+1)%20=(j+1)%20 by omega,show (j%20+2)%20=(j+2)%20 by omega] using f

theorem drift (x : Row) (t : Nat) (z : Int) :
    frame x (t+1) z=(frame x t z ^^ (frame x t (z+1) || frame x t (z+2))) := by
  simp only [Ruler.frame,run,step,localRule]
  rw [show z+↑(t+1:Nat)-1=z+↑t by omega,
    show z+↑(t+1:Nat)=z+1+↑t by omega,show z+1+↑t+1=z+2+↑t by omega]

theorem East.stays (h : East x k) (t : Nat) : East (frame x t) (k+t) := by
  induction t with
  | zero => rwa [Ruler.origin,Nat.add_zero]
  | succ t ih =>
    intro z l
    rw [drift,ih _ l,ih _ (by omega),ih _ (by omega),wind,wind,wind,wind,
      ←Nat.add_assoc,phaseNext,show (z+1-1).toNat=(z-1).toNat+1 by omega,
      show (z+2-1).toNat=(z-1).toNat+2 by omega]

theorem East.input (h : East x k) : triple (x 2) (x 1)=Dispatch.wire (8+k) := by
  have e : ∀j : Fin 12,triple (phaseBit j 1) (phaseBit j 0)=Dispatch.wire (8+j) := by
    decide +kernel
  rw [h _ (by decide),h _ (by decide)]
  change triple (phaseBit k 1) (phaseBit k 0)=_
  have f := e ⟨k%12,by omega⟩
  have g : Dispatch.wire (8+k%12)=Dispatch.wire (8+k) := by
    unfold Dispatch.wire
    congr 1
    omega
  simpa only [phaseBit,Nat.mod_mod,g] using f

theorem western_next (x : Row) (t : Nat) :
    western (frame x (t+1))=
      fill (triple (frame x t 2) (frame x t 1)) (western (frame x t)) := by
  funext j
  rw [western,drift]
  match j with
  | 0 =>
    change (frame x t 0 ^^ (frame x t 1 || frame x t 2))=
      (frame x t 0 ^^ (triple (frame x t 2) (frame x t 1)).opened)
    cases frame x t 1 <;> cases frame x t 2 <;> rfl
  | 1 =>
    change (frame x t (-1) ^^ (frame x t 0 || frame x t 1))=
      (frame x t (-1) ^^ (frame x t 0 || (triple (frame x t 2) (frame x t 1)).bit))
    cases frame x t 1 <;> cases frame x t 2 <;> rfl
  | j+2 =>
    rw [show -↑(j+2:Nat)+1= -(↑(j+1:Nat):Int) by omega,
      show -↑(j+2:Nat)+2= -(↑j:Int) by omega]
    rfl

theorem clockNext (a t : Nat) :
    Dispatch.strip a (t+1)=fill (Dispatch.wire t) (Dispatch.strip a t) := by
  have f : ∀r : Fin 12,Dispatch.idle (r.val+1)=Dispatch.wire r :: Dispatch.idle r := by
    decide +kernel
  have g : Dispatch.wire (t%12)=Dispatch.wire t := by
    unfold Dispatch.wire;congr 1;omega
  have e := f ⟨t%12,by omega⟩
  dsimp only at e
  rw [g] at e
  rw [Dispatch.instant,Dispatch.instant,←fillTrace,e.symm]
  by_cases l : t%12=11
  · rw [show (t+1)%12=0 by omega,show (t+1)/12=t/12+1 by omega,
      l,show Dispatch.idle 12=stack 1 from rfl,add]
    rfl
  rw [show (t+1)%12=t%12+1 by omega,show (t+1)/12=t/12 by omega]

end Three

end Rule30.Grid.Revisit.Visit
