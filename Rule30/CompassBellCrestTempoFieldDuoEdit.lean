import Rule30.CompassBellCrestTempoFieldDuoTrial

namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Duo
open Rule30.HiddenTile
open Rule30.HiddenTile.Difference.Pivot.Five.Stock (flip)

def low := place 20+12
def high := place 20+17
def revised (x : Row) (a : Bool) := flip (run x (delay a)) (low+↑(delay a))

variable {x : Row} {a b : Bool}

theorem System.switch (s : System x a b) :
    System (flip x high) (!a) b ∧ System (flip x low) a (!b) := by
  have g := cells a b
  rw [System,System,g.2.2.1,g.2.2.2]
  exact ⟨State.alter s 17,State.alter s 12⟩

theorem System.revise (s : System x a b) :
    State (run (revised x a) (8-delay a)) 19 (later (bits a b) (delay a)) := by
  have l : delay a≤6 := by cases a <;> decide
  constructor
  · intro i hi
    rw [←State.next s |>.1 i hi,show 8=delay a+(8-delay a) by omega,
      Nat.add_sub_cancel_left,run_add]
    apply light_cone
    intro w h u
    rw [revised,Rule30.HiddenTile.Difference.Pivot.Five.Stock.flip,if_neg
      (by unfold low place at *;omega)]
  have f := rolled (State.packet s) (delay a)
  have g := Rule30.HiddenTile.Difference.Pivot.Tempo.Field.Tap.change f 21
  rw [show place (19+1)-9+↑(delay a)+↑(21:Nat)=low+↑(delay a) by unfold low place;omega] at g
  have r := rolled g (8-delay a)
  rw [show place (19+1)-9+↑(delay a)+↑(8-delay a)=place 19 by unfold place;omega,
    show 9+width (19+1)-2*delay a-2*(8-delay a)=width 19 by unfold width;omega] at r
  exact r

theorem System.effect (s : System x a b) :
    let z := revised x a
    run z (112-delay a) firstCell=a ∧ run z (152-delay a) secondCell=(!b) ∧
      (rings z ↔ (a || !b)=true) := by
  obtain ⟨_,u,_,w,g⟩ := chain s.revise false false
  obtain ⟨a1,a2,a3,a4⟩ := secondTap a b
  have f := u.control.trans a1
  have t := w.control.trans a2
  have l : delay a≤6 := by cases a <;> decide
  dsimp only [mark] at t g
  simp only [Bool.false_eq_true,↓reduceIte,←run_add] at f t g
  rw [show 8-delay a+104=112-delay a by omega] at f t g
  rw [show 112-delay a+40=152-delay a by omega] at t g
  refine ⟨f,t,?_⟩
  rw [reports g a3 (by omega),←signal,a4]

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Duo
