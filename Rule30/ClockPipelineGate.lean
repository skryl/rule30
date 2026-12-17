import Rule30.ClockPipelineStage

/-!
Each stage restores a common downstream row below the next pin.
At the pin itself Rule 30 writes the answer. The earlier signal
can keep evolving on higher rays, which remain unrestricted.
-/
namespace Rule30.ClockPipeline.Stage
open Ruler (frame)
open ForwardLoom
open Weave (width)
open Quad.Glider.Courier (Below)
open HiddenTile (Strip)
open ClockSelector (Contact Choice lay laid timed testBit splice above)

def source (c : Stage) (j : Int) (x : Row) :=
  lay (Weave.place x (j+398+↑(width c.line)) c.line) (j+398)
    c.phase (testBit c.phase c.date) false

def plant (c : Stage) (j : Int) (x y : Row) :=
  splice (c.source j x) y (j+6) c.phase (c.date+306)

variable {c : Stage} {x : Row} {j : Int} {s : Bool}

theorem enters (v : x (c.pin j)=s) (valid : c.Valid s) :
    Choice (c.source j x) (j+6) c.phase (c.date+306) (c.answer s) := by
  let k := j+398+↑(width c.line)
  let z := Weave.place x k c.line
  let t := c.when (c.total s)
  have h := Weave.loaded x k c.line
  have e : z (k+957)=s := (Weave.upper _ _ _ (by omega)).trans v
  have f : ∀ i≥j+398, c.source j x i=z i := fun _ hi => if_pos hi
  have a : Contact (c.source j x) (j+398) c.phase t true (testBit c.phase t) := by
    refine ⟨?_,?_,?_⟩
    · intro u hu i hi
      have q := h.idle e (t:=u) (by rw [(c.arrives s).2];exact hu)
      rw [show k-↑(width c.line)=j+398 by unfold k;omega] at q
      rw [Ruler.same f _ _ (by omega)]
      exact q i hi
    · have q := h.arrive e
      rw [(c.arrives s).1,(c.arrives s).2,show k-↑(width c.line)=j+398 by unfold k;omega] at q
      intro i hi
      rw [Ruler.same f _ _ (by omega)]
      exact q i hi
    · have q : (c.phase+t)%34=28 := c.aligned s
      rw [testBit,show Weave.phase true=28 by rfl]
      by_cases l : (c.phase+t)%68 ≥ 34 <;> simp [l] <;> omega
  have r : c.answer s = decide (t=c.date) := by
    apply Bool.eq_iff_iff.mpr
    simp only [answer,decide_eq_true_eq]
    unfold t date when
    omega
  rw [r,show j+6=j+398-392 by omega]
  unfold Valid at valid
  exact timed (laid ..) a (by unfold t date when;omega) c.even

theorem high (c : Stage) (j : Int) (x y : Row) (i : Int) (hi : c.pin j≤i) :
    c.plant j x y i=x i := by
  unfold pin at hi
  rw [plant,splice,above _ _ _ _ _ i (by omega),source,lay,if_pos (by omega)]
  exact Weave.upper _ _ _ hi

theorem common (c : Stage) (j : Int) (x x' y : Row) :
    Below (c.plant j x y) (c.plant j x' y) (c.pin j) := by
  intro i hi
  by_cases l : i<j+6
  · exact ClockSelector.common _ _ _ _ _ _ i l
  rw [plant,plant,splice,splice,above _ _ _ _ _ i (by omega),above _ _ _ _ _ i (by omega)]
  by_cases e : i<j+398
  · simp only [source,lay,if_neg (show ¬j+398≤i by omega),if_pos (show j+398-392≤i by omega)]
  rw [source,source,lay,lay,if_pos (by omega),if_pos (by omega)]
  exact Weave.separate _ _ _ _ hi

theorem deliver (v : x (c.pin j)=s) (valid : c.Valid s) (y : Row) :
    Strip (frame (c.plant j x y) c.ticks) j 4 (Forward.state (c.answer s)) ∧
    Below (frame (c.plant j x y) c.ticks) y j := by
  have z := ClockSelector.install (enters v valid) y
  rw [show j+6-6=j by omega] at z
  exact z

end Rule30.ClockPipeline.Stage
