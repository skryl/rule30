import Rule30.Quad.GliderChoiceWait
import Rule30.Quad.GliderChoiceUndo

/-! A second causality check. At any positive countdown test, a
single-cell change at either control sample releases a different
response. In both cases the entire subsequent program is ready.
These are separate experiments, not steps in the simulation. -/
namespace Rule30.Quad.Glider.Choice
open Ruler Packet
open Table (Stable Port)

variable {x : Row} {j : Int} {s : Stream} {p : Bool} {t : Nat}

set_option maxRecDepth 9000 in
set_option maxHeartbeats 2000000 in
private theorem highCheck (p : Bool) (i : Fin 46) :
    agree 2 (evolve (altered p) i.val >>> 2753) (Table.line (44+early p+i.val))=true := by
  cases p <;> decide +revert +kernel

private theorem highTrace (h : Has x (j-2753) 2845 (altered p)) :
    Stable x j (44+early p) 46 := by
  intro i hi
  refine Has.replace (a:=evolve (altered p) i >>> 2753) ?_ (Nat.le_refl _)
    (eq:=highCheck p ⟨i,hi⟩)
  intro m hm
  rw [Nat.testBit_shiftRight,after h i (m:=2755) (by omega) (2753+m) (by omega)]
  congr 1;omega

private theorem follow (h : Has x (j-2753) 2753 (altered p))
    (g : Stable x j (44+early p) t) (e : t≤46) :
    Has (frame x t) (j-2753) 2753 (evolve (altered p) t) := by
  let y : Row := fun i => if i<j-2753 then x i else (altered p).testBit (i-(j-2753)).toNat
  have a : Has y (j-2753) 2845 (altered p) := by
    intro i hi
    simp only [y,if_neg (show ¬j-2753+↑i<j-2753 by omega),
      show (j-2753+↑i-(j-2753)).toNat=i by omega]
  have w : Courier.Below x y j := by
    intro i hi
    by_cases b : i<j-2753
    · simp [y,b]
    simp only [y,if_neg b,h (i-(j-2753)).toNat (by omega),show j-2753+↑(i-(j-2753)).toNat=i by omega]
  have z := g.equal (fun i hi => highTrace a i (by omega)) w
  intro i hi
  rw [z _ (by omega)]
  exact after a t (m:=2753) (by omega) i hi

def start (x : Row) (j : Int) (p : Bool) := Tally.flip (frame x (early p)) (j-3)

private theorem redirected (h : Idle x j s) (e : early p+t≤46) :
    Has (frame (start x j p) t) (j-2753) 2753 (evolve (altered p) t) := by
  apply follow _ _ (by omega)
  · have b := Tally.flipped (h.wait (t:=early p) (by omega)) 2750
    rw [show j-2753+↑(2750:Nat)=j-3 by omega] at b
    exact b
  intro i hi m hm
  have eq : ∀ k≥j,start x j p k=frame x (early p) k := by
    intro k hk
    rw [start,Tally.flip,Courier.set,if_neg (by omega)]
  rw [same eq i _ (by omega),←add,Nat.add_assoc]
  exact h.quiet _ (by omega) _ hm

private theorem forward (h : Idle x j s) (p : Bool) :
    Send (frame (start x j p) (2114-early p)) (j-2753) (!p) s := by
  let y := frame (start x j p) (46-early p)
  have l : early p≤46 := by cases p <;> decide
  have d : Courier.Below y (frame x 46) (j-2753) := by
    intro k hk
    change frame (start x j p) (46-early p) k=frame x 46 k
    rw [show 46=early p+(46-early p) by omega]
    rw [Nat.add_sub_cancel_left,add x]
    unfold frame
    apply light_cone
    intro i _ hi
    rw [start,Tally.flip,Courier.set,if_neg (by omega)]
    rfl
  have u := h.ready.unit.keep (d.mono (by rw [Kind.width];omega))
  have a := h.ready.tape.keep (d.mono (by omega))
  have b : Has y (j-2753) 2753 (trigger p).raw := redirected h (by omega)
  have e : Stable y (j-2753) 46 2068 ∧ Port (frame y 2068) (j-2753) (!p) := earlyPath p b
  have g := e.1
  rw [show j-2753=j-6513+↑Kind.send.width by rw [Kind.width];omega] at g
  have w := u.stable g (by decide)
  rw [show 2114-early p=(46-early p)+2068 by omega,add]
  refine ⟨e.2,?_,?_⟩
  · rw [show j-2753-3760=j-6513 by omega]
    exact (u.wait g (by decide)).align (by decide)
  rw [show j-2753-3760=j-6513 by omega]
  exact (a.wait w (by decide)).align (by decide)

theorem Idle.release (h : Idle x j s) (p : Bool) :
    let y := start x j p
    frame x (early p) (j-3)=(!p) ∧ y (j-3)=p ∧
    frame y (34-early p) (j-41)=p ∧ frame y (34-early p) (j-29)=p ∧
    frame y (2114-early p) (j-2748)=(!p) ∧
    Machine (frame y (4974+46*(!p).toNat-early p)) (j-6513) p s := by
  have z : frame x (early p) (j-3)=(!p) := by
    cases p
    · exact (h.probe false).control.1
    exact (h.probe true).control.2
  have a := redirected (p:=p) (t:=34-early p) h (by cases p <;> decide)
  have b := forward h p
  have w := b.port.bit
  rw [show j-2753+5=j-2748 by omega] at w
  have g := b.step.2
  rw [←add,show j-2753-3760=j-6513 by omega,Bool.not_not,
    show 2114-early p+time (!p)=4974+46*(!p).toNat-early p by cases p <;> decide] at g
  dsimp only
  refine ⟨z,?_,?_,?_,w,g⟩
  · rw [start,Tally.flip,Courier.set,if_pos rfl,z,Bool.not_not]
  · rw [show j-41=j-2753+↑(2712:Nat) by omega]
    exact (a 2712 (by decide)).symm.trans (by cases p <;> decide +kernel)
  rw [show j-29=j-2753+↑(2724:Nat) by omega]
  exact (a 2724 (by decide)).symm.trans (by cases p <;> decide +kernel)

end Rule30.Quad.Glider.Choice
