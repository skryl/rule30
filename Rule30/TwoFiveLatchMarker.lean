import Rule30.TwoFiveLatchRun

/-!
A single ten-bit word tested every tick at velocity −6/13. A hit
can only occur at a test boundary on a won packet, when the next
command is a false terminal. The exclusion works for arbitrary
exteriors and all five incoming states.
-/
namespace Rule30.Two.Feedback.Five.Latch.Marker
open Recurrent Packet Plan.Packed

def site (t : Nat) : Int := -4-↑(6*t/13)
def seen (x : Row) (t : Nat) := Has (run x t) (site t) 10 225

def detector : Detector := ⟨-4,List.ofFn fun i : Fin 10 => (225:Nat).testBit i.val,by decide⟩

theorem read (x : Row) (t : Nat) :
    seen x t ↔ detector.fires (fun i => run x t (i-↑(6*t/13))) := by
  simp only [seen,Has,detector,Detector.fires,List.length_ofFn,List.get_eq_getElem,
    List.getElem_ofFn,site]
  constructor
  · intro h i
    rw [show (-4:Int)+i.val-↑(6*t/13)= -4-↑(6*t/13)+i.val by omega]
    exact (h i.val i.isLt).symm
  intro h i l
  have z := (h ⟨i,l⟩).symm
  simpa only [show (-4:Int)+i-↑(6*t/13)= -4-↑(6*t/13)+i by omega] using z

theorem advance (x : Row) (k j : Nat) :
    seen x (13*k+j) ↔ seen (frame x k) j := by
  unfold seen Has frame
  simp only [translate,run_add,site]
  have eq (i : Nat) : (-4:Int)-↑(6*(13*k+j)/13)+i= -4-↑(6*j/13)+i-6*k := by omega
  simp only [eq]

private def possible (z n : Nat) (j : Fin 13) : Bool :=
  let v := j.val
  let d := v+6*v/13
  let a := evolve z v
  decide (∀ i : Fin 10, d≤15+i.val → 15+i.val-d+2*v<n →
    (225:Nat).testBit i.val=a.testBit (15+i.val-d))

private theorem necessary {x : Row} {n z : Nat} {j : Fin 13}
    (h : Has x (-19) n z) (v : seen x j.val) : possible z n j=true := by
  apply decide_eq_true
  intro i w l
  have e := h.after (m:=n-2*j.val) j.val (by omega)
  rw [v i.val i.isLt,e _ (by omega),site]
  congr 1 <;> omega

set_option maxHeartbeats 4000000 in
private theorem early (a : Test) (s : State) (j : Fin 13) :
    possible (a.first s) 27 j=true → j.val=0 ∧ s=0 ∧ a=⟨true,false⟩ := by
  rcases a with ⟨b,c⟩
  decide +revert +kernel

set_option maxHeartbeats 4000000 in
private theorem late (a : Test) (s : State) (j : Fin 13) :
    possible (join 1 19 140453 (evolve (a.first s) 13)) 26 j=false := by
  rcases a with ⟨b,c⟩
  decide +revert +kernel

theorem exact {x y : Row} {a : Test} {s : State} (h : a.gate.Live x y s)
    {j : Nat} (l : j<26) :
    seen x j ↔ j=0 ∧ s=0 ∧ a=⟨true,false⟩ := by
  obtain ⟨p,q⟩ := windows h
  constructor
  · intro e
    by_cases z : j<13
    · exact early a s ⟨j,z⟩ (necessary p e)
    let k : Fin 13 := ⟨j-13,by omega⟩
    rw [show j=13*1+k.val by change j=13*1+(j-13);omega,advance] at e
    have r := necessary (j:=k) q e
    rw [late] at r
    contradiction
  rintro ⟨rfl,rfl,rfl⟩
  intro i hi
  have eq : ∀ u : Fin 10, (225:Nat).testBit u.val=
      (Test.first ⟨true,false⟩ 0).testBit (15+u.val) := by decide +kernel
  have e := eq ⟨i,hi⟩
  change (225:Nat).testBit i = (Test.first ⟨true,false⟩ 0).testBit (15+i) at e
  rw [e,p _ (by omega)]
  change x _ = x (-4+i)
  congr 1 <;> omega

end Rule30.Two.Feedback.Five.Latch.Marker
