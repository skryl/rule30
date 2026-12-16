import Rule30.MovingReelMarchRun

/-!
A single change to the generated low token at any handoff changes
all later readings. The western driving traces agree on both runs.
These edits are diagnostic only.
-/
namespace Rule30.MovingReel.March
open ForwardLoom.Braid (view view_run)
open Center.Reverse (word)

def put (z : Row) : Row := fun j=>if j=3 then true else z j
def edited (z : Row) (k : Nat) : Row := fun j=>
  if j=position k+3 then true else run z (26*k) j

variable {z y : Row} {b c : Bool} {k t : Nat}

theorem Live.raise (h : Live z false) : Live (put z) true := by
  refine ⟨fun j l=>by rw [put,if_neg (by omega),h.west _ l],?_⟩
  have a : word z 0 7=82 := h.token
  have l : word (put z) 0 3=2 := by
    rw [Center.words_equal (y:=z) (b:=0) (fun i _=>by rw [put,if_neg (by omega)]),
      ←cropped z 0 3 7 (by decide),a]
  change word (put z) 0 (3+1)=10
  rw [joined,l]
  rfl

theorem Live.independent (a : Live z b) (d : Live y c) (k t i : Nat) (l : t≤26) :
    run z (26*k+t) (position k+site i)=run y (26*k+t) (position k+site i) := by
  have g := (((a.recur k).along l).left i).trans (((d.recur k).along l).left i).symm
  rw [station,station,view_run,view_run,view,view] at g
  rw [run_add,run_add];exact g

theorem Live.changed (h : Live z false) (k : Nat) : Live (view (edited z k) (position k)) true := by
  rw [show view (edited z k) (position k)=put (station z k) by
    funext j
    simp only [view,edited,put,station,show position k+j=position k+3 ↔ j=3 by omega]]
  exact (h.recur k).raise

theorem Live.intervention (h : Live z false) (k t : Nat) :
    run z (26*(k+t)) (position (k+t)+3)=false ∧
    run (edited z k) (26*t) (position (k+t)+3)=true := by
  refine ⟨(h.recur (k+t)).pin,?_⟩
  have g := ((h.changed k).recur t).pin
  rw [station,view_run,view,view,show position k+(position t+3)=position (k+t)+3 by
    unfold position;omega] at g
  exact g

end Rule30.MovingReel.March
