import Rule30.GridRevisitVisitQuadPulseBeatTriad

/-!
A later change of either high bit persists in the small counter. For a growing window of later increments it leaves the whole older train intact. The number of simultaneous updates can be arbitrarily large.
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

namespace Quad.Pulse.Beat.Toggle.Triad
open Ruler (frame)

variable {x : Row} {j k d : Nat}

theorem separate (h : Status (frame x (96*d-31)) (j+d) false)
    (l : d≤2*j) (p : 0<d) (k : Nat) :
    Status (frame (assignHigh x k) (96*d-31)) (j+d) false := by
  intro t w
  have a : (Field.register false).length=11 := by rfl
  rw [List.length_append,List.length_reverse,stack,Field.train_size,a,amount,
    if_neg (by decide)] at w
  have equal (i : Int) (z : i≤2-↑(port (j+d))) :
      frame (frame (assignHigh x k) (96*d-31)) t i=frame (frame x (96*d-31)) t i := by
    rw [←Ruler.add,←Ruler.add,Ruler.frame,Ruler.frame]
    apply light_cone
    intro r _ q
    exact cell x k r (by unfold port at z;omega) (by unfold port at z;omega)
  have e : t<((stack (amount (j+d) false)).reverse++Field.register false).length := by
    rw [List.length_append,List.length_reverse,stack,Field.train_size,a,amount,
      if_neg (by decide)]
    exact w
  rw [←h t e,trit,trit,equal _ (by omega),equal _ (by omega)]

theorem pair (j : Nat) : Status (frame (runFrom false) (96*j)) j false ∧
    Displays (frame (runFrom false) (96*j+31)) j :=
  ⟨active false _,(visit j).showing⟩

theorem together (h : j%2=k%2) (l : d≤2*j) (p : 0<d) :
    let x := frame (runFrom false) (96*j+31)
    let y := assignHigh x k
    Displays (frame y (96*d)) (k+d) ∧
    Status (frame y (96*d-31)) (j+d) false ∧
    frame y (96*d-31+8) (2-↑(port (j+d)))=true := by
  have v := active false (j+d)
  rw [show 96*(j+d)=96*j+31+(96*d-31) by omega,Ruler.add] at v
  have a := separate v l p k
  refine ⟨(visit j).control h _,a,?_⟩
  rw [Ruler.add]
  exact a.raw (by omega)

theorem independent (j : Nat) :
    ∀a b : Bool,∃k : Nat, k<8 ∧ k%2=j%2 ∧ k.testBit 1=a ∧ k.testBit 2=b ∧
      let x := assignHigh (frame (runFrom false) (96*j+31)) k
      (∀d,Displays (frame x (96*d)) (k+d)) ∧
      ∀d,0<d → d≤2*j → Status (frame x (96*d-31)) (j+d) false := by
  intro a b
  let k := j%2+2*a.toNat+4*b.toNat
  have u : k<8 ∧ k%2=j%2 ∧ k.testBit 1=a ∧ k.testBit 2=b := by
    unfold k
    rcases (by omega : j%2=0 ∨ j%2=1) with h|h <;>
      rw [h] <;> cases a <;> cases b <;> decide
  exact ⟨k,u.1,u.2.1,u.2.2.1,u.2.2.2,(visit j).control u.2.1.symm,
    fun d p e => (together u.2.1.symm e p).2.1⟩

end Quad.Pulse.Beat.Toggle.Triad

end Rule30.Grid.Revisit.Visit
