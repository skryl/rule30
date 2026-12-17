import Rule30.ClockPipelineArithmetic

/-!
Preparation of one arithmetic stage consults only a finite part of
its continuation at any given position. In the moving coordinates
of the next input, each extra stage pushes all possible differences
strictly farther west.
-/
namespace Rule30.ClockRecurrence
open ClockPipeline
open Quad.Glider.Courier (paste pull scan rewind)
open ClockAlarm (shift)

def Same (x y : Row) (r : Int) := ∀ i≥r, x i=y i

variable {x y : Row} {r : Int}

theorem Same.pulled (h : Same x y r) (u : Row) (j : Int) :
    Same (pull u x j) (pull u y j) r := by
  have e (n : Nat) (hn : r≤j-↑n) : scan u x j n=scan u y j n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [scan,scan,ih (by omega),h _ hn]
  intro i l
  by_cases w : i<j
  · rw [pull,pull,if_pos w,if_pos w,e _ (by omega)]
  rw [pull,pull,if_neg w,if_neg w]

theorem Same.pasted (h : Same x y r) (u : Row) (j : Int) :
    Same (paste u x j) (paste u y j) r := by
  intro i l
  simp only [paste,h _ l]

theorem Same.rewind (h : Same x y r) (u : Row) (j : Int) (t : Nat) :
    Same (rewind u x j t) (rewind u y j t) r := by
  induction t generalizing u with
  | zero => exact h.pasted _ _
  | succ t ih => exact (ih _).pulled _ _

theorem Same.prepare (h : Same x y r) (u : Row) (j : Int) (p t : Nat) :
    Same (ClockSelector.prepare u x j p t) (ClockSelector.prepare u y j p t) r :=
  (h.rewind _ _ _).pasted _ _

theorem Same.plant (h : Same x y r) (c : Stage) (j : Int) (u : Row) :
    Same (c.plant j u x) (c.plant j u y) r :=
  (h.prepare _ _ _ _).prepare _ _ _ _

def span (c : Stage) := 398+ForwardLoom.Weave.width c.line+957

theorem pos (c : Stage) : 0<span c := by unfold span;omega

theorem pin (c : Stage) : c.pin (-(span c:Int))=0 := by
  unfold Stage.pin span
  omega

def empty : Row := fun _ => false

def place (c : Stage) (y : Row) :=
  c.plant (-(span c:Int)) empty (shift y (span c))

theorem upper (c : Stage) (y : Row) (i : Int) (l : 0≤i) : place c y i=false :=
  c.high _ _ _ _ (by rw [pin];exact l)

theorem Same.place (h : Same x y r) (c : Stage) :
    Same (place c x) (place c y) (r-span c) := by
  have w : Same (shift x (span c)) (shift y (span c)) (r-span c) :=
    fun i hi => h _ (by omega)
  exact w.plant _ _ _

end Rule30.ClockRecurrence
