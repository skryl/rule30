import Rule30.ForwardLoomRejoinCode

/-! The physical reply enters the second writer at tick 1758.
No external command selects its starting phase. -/
namespace Rule30.ForwardLoom.Rejoin
open Seam Watched.Control

def store (b flip : Bool) (w : Word) := visit program (tape (script w)) (chosen b flip)
def again (b flip : Bool) (w : Word) := machine w (exit b flip)

theorem before (b : Bool) (w : Word) :
    Recall.Travel (input b w) 1468 (store b false w) := by
  have e := Recall.readyAt (Recall.full 5 25 b) 208 (rest w)
  rw [Recall.release,Recall.counts] at e
  exact e

theorem arrive (b flip : Bool) (w : Word) :
    Recall.Travel (store b flip w) 290 (again b flip w) := by
  have e := route (admits b flip) (tape (script w))
  rw [count] at e
  exact e

theorem handoff (b : Bool) (w : Word) :
    Recall.Travel (input b w) 1758 (again b false w) :=
  (before b w).join (arrive b false w)

theorem reverse (b : Bool) (w : Word) :
    Recall.reverseAt (run (input b w) 1468) 84=store b true w := by
  rw [(before b w).eq,store,visit,Recall.change]
  rfl

set_option maxRecDepth 10000 in
theorem together (w : Word) :
    let X := run (input true w) 1468
    let Y := run (input false w) 1468
    LeftOf X Y 84 ∧ X 85≠Y 85 := by
  have g := Recall.erased (Recall.full 5 25 true) (Recall.full 5 25 false)
    (k:=208) (s:=84) (Recall.Gate.same Recall.example85) (rest w)
  rw [Recall.release,Recall.release,Recall.counts,Recall.counts] at g
  refine ⟨g,?_⟩
  dsimp only
  rw [(before _ _).eq,(before false _).eq]
  rw [store,store,visit,visit,show (85:Int)=1+↑(84:Nat) by rfl,right,right,chosen,chosen]
  simp only [Bool.false_eq_true,if_false,archive]
  exact (Recall.Gate.pin Recall.example85)

end Rule30.ForwardLoom.Rejoin
