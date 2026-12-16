import Rule30.ForwardLoomParcelSingle

/-! One cell on the raw delivery, one at the write, and two on
the return. All trial runs use the same future controls. -/
namespace Rule30.ForwardLoom.Parcel
open Seam Cycle

theorem linked (b : Bool) (k : Nat) :
    let X := Parcel.input b (Parcel.tape k)
    let Z := changeOne (run X 43)
    let U := Recall.reverseAt (run X 76) 2
    run X 43 1=b ∧ run X 76 3=b ∧ run X (time k+22) 4=b ∧
    run Z 33 3=(!b) ∧ run Z (time k+22-43) 4=(!b) ∧
    run U (time k+22-76) 4=(!b) := by
  have r (c : Bool) : run (Parcel.input c (Parcel.tape k)) 76 3=c := by
    have a := actual c (Parcel.tape k)
    simp only [returned,packet,List.cons.injEq,and_true] at a
    exact a.2.2.2
  have j (c : Bool) : run (Parcel.input c (Parcel.tape k)) (time k+22) 4=c := by
    have a := (readBack c false k).2.2.1
    rw [←atWrite,←run_add,←run_add,Bool.xor_false] at a
    rw [show time k+22=76+(86+108*k)+22 by unfold time;omega]
    exact a
  have d := (readBack b true k).2.2.1
  rw [←run_add,Bool.xor_true] at d
  dsimp only
  rw [lone,←run_add,←run_add,
    show 43+(time k+22-43)=time k+22 by unfold time;omega,
    show time k+22-76=86+108*k+22 by unfold time;omega]
  refine ⟨?_,r _,j _,r _,j _,?_⟩
  · rw [show 43=42+1 from rfl,run_add]
    exact (contact b _).2.2.2
  rw [show Recall.reverseAt (run (Parcel.input b (Parcel.tape k)) 76) 2=trial b true k
      from editWrite b k]
  exact d

end Rule30.ForwardLoom.Parcel
