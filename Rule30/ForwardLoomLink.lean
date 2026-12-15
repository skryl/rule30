import Rule30.ForwardLoomLanding

/-!
Prepare the next receiver underneath a latch. Its final data position
is supplied by the preceding physical write. No bit is supplied at run
time. In particular the preparation of the lower rays is independent
of both input cells of this latch.
-/
namespace Rule30.ForwardLoom.Latch
open Ruler (frame)
open Quick.Seven.Library.Steer

def goal (y : Row) (r : Int) (n : Nat) : Row := fun i =>
  if i<r+↑(ticks n) then y i else
  if i=r+↑(ticks n) then false else run (idle r n) (ticks n) i

def prepare (y : Row) (r : Int) (n : Nat) :=
  Back.repair (idle r n) (ticks n) (r+↑(ticks n)) (goal y r n)

variable {x y : Row} {r : Int} {n : Nat} {a b : Bool}

private theorem restore (y : Row) (r : Int) (n : Nat) :
    run (prepare y r n) (ticks n)=goal y r n ∧
    ∀ u≤ticks n, ∀ i>r+↑u, run (prepare y r n) u i=run (idle r n) u i := by
  have e : ∀ i>r+↑(ticks n), goal y r n i=run (idle r n) (ticks n) i := by
    intro i hi
    rw [goal,if_neg (by omega),if_neg (by omega)]
  simpa only [prepare,Int.add_sub_cancel] using Back.restore e

private theorem above (y : Row) (r : Int) (n u : Nat) (hu : u≤ticks n)
    (i : Int) (hi : r<i) :
    frame (prepare y r n) u i=frame (idle r n) u i :=
  (restore y r n).2 _ hu _ (by omega)

theorem Ready.link (h : Ready x r n a b)
    (l : ∀ i≤r, x i=prepare y r n i) :
    (∀ i<r+↑(ticks n), run x (ticks n) i=y i) ∧
    frame x (time n) r=true ∧ run x (ticks n) (r+↑(ticks n))=result a b := by
  have d := h.drive
  have eq (u : Nat) (le : u≤time n) : ∀ i≤r, frame x u i=frame (prepare y r n) u i := by
    induction u with
    | zero => rw [Ruler.origin,Ruler.origin];exact l
    | succ u ih =>
      have same (j : Int) (hj : j≤r+2) : frame x u j=frame (prepare y r n) u j := by
        by_cases low : j≤r
        · exact ih (by omega) _ low
        exact (d.before _ (by omega) _ (by omega) hj).trans
          (above y r n u (by unfold ticks;omega) j (by omega)).symm
      intro i lo
      rw [Ruler.add,Ruler.add,Rotor.tick,Rotor.tick,same i (by omega),
        same (i+1) (by omega),same (i+2) (by omega)]
  have same (j : Int) (hj : j≤r+1) : frame x (time n) j=frame (prepare y r n) (time n) j := by
    by_cases low : j≤r
    · exact eq _ (Nat.le_refl _) j low
    rw [above _ _ _ _ (by unfold ticks;omega) _ (by omega),
      show j=r+1 by omega,d.side,d.clock.1]
  have final (i : Int) (hi : i≤r) :
      frame (prepare y r n) (ticks n) i=(if i=r then false else y (i+↑(ticks n))) := by
    rw [frame,(restore y r n).1,goal]
    by_cases h : i=r
    · rw [h,if_neg (by omega),if_pos rfl,if_pos rfl]
    rw [if_pos (by omega),if_neg h]
  constructor
  · intro j lt
    let i := j-↑(ticks n)
    have e := final i (by unfold i;omega)
    rw [if_neg (by unfold i;omega),show i+↑(ticks n)=j by unfold i;omega] at e
    have jx : run x (ticks n) j=frame x (ticks n) i := by rw [frame];congr 1;unfold i;omega
    rw [jx]
    rw [←e,ticks,Ruler.add,Ruler.add,Rotor.tick,Rotor.tick,same i (by unfold i;omega),
      same (i+1) (by unfold i;omega),same (i+2) (by unfold i;omega)]
  have e := final r (Int.le_refl _)
  rw [if_pos rfl,ticks,Ruler.add,Rotor.tick,above _ _ _ _ (by unfold ticks;omega) (r+1) (by omega),
    above _ _ _ _ (by unfold ticks;omega) (r+2) (by omega),d.clock.1,d.clock.2,
    ←same _ (by omega)] at e
  have high : frame x (time n) r=true := by simpa using e
  refine ⟨high,?_⟩
  change frame x (ticks n) r=result a b
  rw [ticks,Ruler.add,Rotor.tick,high,d.side,d.input]
  simp

end Rule30.ForwardLoom.Latch
