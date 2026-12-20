import Rule30.GridRevisitVisitQuadPulseBeatMeetLoopRun

/-!
An ultimately periodic program has a common ultimately periodic western input. A complete suffix recurs at two different cuts on one legal orbit. Left permutivity then forces a spatial period on the initial tape, which is identical across countdown inputs.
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

namespace Quad.Pulse.Beat.Toggle.Meet.Lane.Loop
open Ruler (frame)
open Three (western)
open Twin.Stage

variable {f : Program} {j k h : Nat}

theorem initialTail (f : Program) (h : Nat) :
    drop (western (input f h)) 36=code f 0 := (ready _ _).payload

theorem periodic (l : Legal f h) (p : j<k) (s : ∀i,f (j+i)=f (k+i)) :
    ∃r q : Nat,0<q ∧
      (∀a i,r≤i → western (input f a) (i+q)=western (input f a) i) ∧
      (∀a i,↑(shift a)<i → input f a i=Three.wind 4 i) := by
  let n := 2*date f k
  let y := crop (input f h) n
  have v := view (input f h) n
  obtain ⟨t,d⟩ := increasing f p
  have g : drop (steps y (date f j)) (n+ray f j)=code f j :=
    ((v.advance _).tail (by unfold n;omega)).trans (orbit l j).payload
  have u : drop (steps y (date f k)) (n+ray f k)=code f k :=
    ((v.advance _).tail (by unfold n;omega)).trans (orbit l k).payload
  have e : drop (steps y (date f k)) (n+ray f j+(ray f k-ray f j))=
      drop (steps y (date f j)) (n+ray f j) := by
    rw [show n+ray f j+(ray f k-ray f j)=n+ray f k by omega,g,u,same s]
  obtain ⟨r,q,b,_,a⟩ := Renew.periodic (by omega) (by omega) e
  refine ⟨r+36,q,b,?_,fun i z w => east _ _ _ w⟩
  intro i z w
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 36≤z)
  have t₀ : drop y (n+36)=code f 0 :=
    (v.tail (by omega)).trans (initialTail f h)
  have q₀ := a (n+36+m) (by omega)
  rw [Nat.add_assoc] at q₀
  change drop y (n+36) (m+q)=drop y (n+36) m at q₀
  rw [t₀] at q₀
  rw [Nat.add_assoc]
  change drop (western (input f i)) 36 (m+q)=drop (western (input f i)) 36 m
  rwa [initialTail]

end Quad.Pulse.Beat.Toggle.Meet.Lane.Loop

end Rule30.Grid.Revisit.Visit
