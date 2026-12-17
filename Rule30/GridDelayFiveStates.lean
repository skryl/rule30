import Rule30.GridDelayFiveSamples

/-! All inputs recur. Each one is read during a certified burst. -/
namespace Rule30.Grid.DelayWord.Five
open Ruler (frame)

set_option maxHeartbeats 1500000 in
theorem all_inputs (d p q z : Bool) (m : Nat) :
    let n := label d p q z
    let x := frame seed (date (choiceDate n)+8*2^26*m)
    let y := frame x (2*later n)
    let i : Int := -28+↑(position n)
    armed x i ∧ burst x i 2 ∧ operation y i ∧
      y i=d ∧ y (i-1)=p ∧ y (i-2)=q ∧ y (i-3)=z := by
  let n := label d p q z
  let x := frame seed (date (choiceDate n)+8*2^26*m)
  let i : Int := (-28:Int)+↑(position n)
  obtain ⟨l,u,b,f,e0,e1,e2,e3⟩ := cases16 d p q z
  obtain ⟨g,h⟩ := repeated (choiceDate n) m
  have a : clean x i := by
    intro r t v
    have z := g (r+28).toNat (by unfold i at t;omega)
    rw [show (-28:Int)+↑(r+28).toNat=r by unfold i at t;omega] at z
    exact z.trans (f ⟨(r+28).toNat,by unfold i at t;omega⟩
      (by dsimp only;unfold i n at t;omega) (by dsimp;omega))
  have c : burst x i 2 := long a _ (by unfold i n;omega)
  dsimp only
  refine ⟨⟨h,a⟩,c,(c (later n) b).2.2.2,?_,?_,?_,?_⟩
  · exact ((Receiver.cone g (2*later n)) (position n) (by unfold n;omega)).trans e0
  · rw [show (-28:Int)+↑(position (label d p q z))-1= -28+↑(position n-1) by unfold n;omega]
    exact ((Receiver.cone g (2*later n)) (position n-1) (by unfold n;omega)).trans e1
  · rw [show (-28:Int)+↑(position (label d p q z))-2= -28+↑(position n-2) by unfold n;omega]
    exact ((Receiver.cone g (2*later n)) (position n-2) (by unfold n;omega)).trans e2
  · rw [show (-28:Int)+↑(position (label d p q z))-3= -28+↑(position n-3) by unfold n;omega]
    exact ((Receiver.cone g (2*later n)) (position n-3) (by unfold n;omega)).trans e3

end Rule30.Grid.DelayWord.Five
