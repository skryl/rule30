import Rule30.GridRevisitVisitThreeWrite

/-!
An unbounded number of five-tick increments on one periodic-background orbit. The result survives the intervening 98,299 ticks as an independently replaceable three-bit causal state.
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

variable {x : Row} {m k v u : Nat}

private theorem doneOf (h : Ready x m k) (e : (u+m)%8=k%8) :
    Done (frame x 5) m (k+1) := by
  have f := Ruler.same (fitsAt h e) 5
  rw [←Ruler.add] at f
  refine ⟨fun z l => (f z (by omega)).trans (eastEq _ _ z l),?_⟩
  intro r l
  have d := atFive u m r l
  rw [Dispatch.strip,show ↑(start m+5:Nat)-↑r=-↑r+(↑(start m+5:Nat):Int) by omega,
    nextWord,show code (u+m+1)=code (k+1) by unfold code;omega] at d
  exact (f _ (by omega)).trans d

theorem Ready.done (h : Ready x m k) : Done (frame x 5) m (k+1) :=
  doneOf h (u:=k+7*m) (by omega)

theorem Done.resume (h : Done x m k) : Ready (frame x 98299) (m+1) k := by
  let u := k+7*m+7
  have e : code (u+m+1)=code k := by unfold code u;omega
  have p : ∀z : Int,-37≤z → x z=frame (launch u) (start m+5) z := by
    intro z l
    by_cases v : 0<z
    · exact (h.east z v).trans (eastEq _ _ _ v).symm
    let r := (-z).toNat
    have a : r<38 := by unfold r;omega
    have d := atFive u m r a
    rw [Dispatch.strip,show ↑(start m+5:Nat)-↑r=z+(↑(start m+5:Nat):Int) by unfold r;omega,
      nextWord,e] at d
    have q := h.field r a
    rw [show -(↑r:Int)=z by unfold r;omega] at q
    exact q.trans d.symm
  have f := Ruler.same p 98299
  rw [←Ruler.add,show start m+5+98299=start (m+1) by unfold start;omega] at f
  refine ⟨fun z l => (f _ (by omega)).trans (eastEq _ _ _ l),?_⟩
  intro r l
  rw [f _ (by omega),Ruler.frame,show -↑r+↑(start (m+1))=(↑(start (m+1)):Int)-↑r by omega]
  have q := atStart u (m+1) r l
  rw [word,show code (u+(m+1))=code k by rw [←Nat.add_assoc];exact e] at q
  exact q

theorem Ready.cycles (h : Ready x m k) (j : Nat) :
    Ready (frame x (98304*j)) (m+j) (k+j) := by
  induction j with
  | zero => simpa only [Nat.mul_zero,Ruler.origin,Nat.add_zero] using h
  | succ j ih =>
    rw [Nat.mul_succ,Ruler.add]
    exact ih.advance

def Runs (x : Row) (k : Nat) := ∀j : Nat,
  Shows (frame x (98304*j)) (k+j) ∧ Shows (frame x (98304*j+5)) (k+j+1)

theorem Ready.runs (h : Ready x m k) : Runs x k := by
  intro j
  rw [Ruler.add _ _ 5]
  exact ⟨(h.cycles j).showing,(h.cycles j).done.showing⟩

theorem forever (k : Nat) : Runs (deck k) k := (loaded k).runs

theorem feedback (k j v : Nat) :
    let u := frame (deck k) (98304*j+5)
    Runs (frame u 98299) (k+j+1) ∧ Runs (frame (write u v) 98299) v := by
  dsimp only
  rw [Ruler.add (deck k) (98304*j) 5]
  have d := ((loaded k).cycles j).done
  exact ⟨d.resume.runs,((d.assignWord v).resume).runs⟩

end Three

end Rule30.Grid.Revisit.Visit
