import Rule30.DoubleTapePentBeatStock

/-!
The last 533 samples are determined by a stock boundary and the
first 533 western cells at the next release. Rule 30 is permutive
in its left input, so these boundary data can be read backwards.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Beat
open Ruler Routing.Op Two.Feedback
set_option Elab.async false

def Edge (x : Row) :=
  ∀ t<533,frame x t 0=stock t (-7) ∧
    (frame x t 0 || frame x t 1)=(stock t (-7) || stock t (-6))

variable {x y z : Row} {t d : Nat} {q : State} {e : Bool}

private theorem recover (a : Edge x) (b : Edge y) (l : t<533)
    (h : Pins (frame x (t+1)) 533 (frame y (t+1))) :
    Pins (frame x t) 533 (frame y t) := by
  have same (k : Nat) (le : k≤533) : ∀ j : Int, -↑k≤j → j≤0 → frame x t j=frame y t j := by
    induction k with
    | zero =>
      intro j lo hi
      rw [show j=0 by omega,(a t l).1,(b t l).1]
    | succ k ih =>
      intro j lo hi
      by_cases z : j=0
      · rw [z,(a t l).1,(b t l).1]
      have u : (frame x t (j+1) || frame x t (j+2))=
          (frame y t (j+1) || frame y t (j+2)) := by
        by_cases g : j= -1
        · subst j;exact (a t l).2.trans (b t l).2.symm
        rw [ih (by omega) _ (by omega) (by omega),ih (by omega) (j+2) (by omega) (by omega)]
      have f := h j (by omega) (by omega)
      rw [Ruler.add,Ruler.add,tick,tick,u] at f
      exact Bool.xor_left_inj.mp f
  exact fun j lo hi => same 533 (by decide) j lo (by omega)

theorem Edge.unique (a : Edge x) (b : Edge y) (h : Pins (frame x 533) 533 (frame y 533))
    (l : t<533) : run x t 0=run y t 0 := by
  have steps (k : Nat) (le : k≤533) : Pins (frame x (533-k)) 533 (frame y (533-k)) := by
    induction k with
    | zero => exact h
    | succ k ih =>
      apply recover a b (by omega)
      rw [show 533-(k+1)+1=533-k by omega]
      exact ih (by omega)
  by_cases z : t=0
  · subst t;exact (a 0 (by decide)).1.trans (b 0 (by decide)).1.symm
  have s := steps (533-t) (by omega) (-↑t) (by omega) (by omega)
  rwa [show 533-(533-t)=t by omega,frame,frame,show -↑t+↑t=(0:Int) by omega] at s

def wake (d : Nat) (x : Row) :=
  shift (frame x (Quad.time d-533)) (-↑(Quad.cells d)-2)

theorem wake_edge (a : Impact d x y q) : Edge (wake d x) := by
  intro i hi
  have h := a.arrive.border (Quad.time d-533+i) (by unfold Quad.time;omega)
  have u (j : Int) : stock (Quad.time d-533+i) (-↑(Quad.cells d)+j)=stock i (j-5) := by
    unfold stock
    apply bit.same
    unfold Quad.cells Quad.time
    omega
  have g (j : Int) : stock (Quad.time d-533+i) (-↑(Quad.cells d)-j)=stock i (-j-5) := u (-j)
  rw [g,g] at h
  rw [wake,move,shift,shift,←Ruler.add,Int.zero_add,show (1:Int)+(-↑(Quad.cells d)-2)=
    -↑(Quad.cells d)-1 by omega]
  exact h

theorem wake_end (a : Impact d x y q) : LeftEq (frame (wake d x) 533) y := by
  intro j hj
  have r := a.send.1 j hj
  rw [shift,Five.Guarded.after,shift] at r
  rw [wake,move,shift,←Ruler.add,show Quad.time d-533+533=Quad.time d by unfold Quad.time;omega,
    show j+(-↑(Quad.cells d)-2)=j+ -2+ -↑(Quad.cells d) by omega]
  exact r

theorem wake_read (x : Row) (e : Bool) (i : Nat) :
    frame x (Quad.time (drift e)-533+i) (line e-↑(Quad.time (drift e)-533+i:Nat))=
      run (wake (drift e) x) i 0 := by
  rw [show run (wake (drift e) x) i 0=frame (wake (drift e) x) i (-↑i)
    by rw [frame,show -↑i+↑i=(0:Int) by omega],wake,move,shift,←Ruler.add]
  congr 1
  unfold line Quad.time Quad.cells
  omega

theorem still (a : Impact (drift e) x Flash.tail q) (l : t<533) :
    run (wake (drift e) x) t 0=stock t (-7-t) := by
  let z := shift (stock 0) (-7)
  have h : Edge z := by
    intro i _
    rw [show z=shift (stock 0) (-7) by rfl,move,phase,Nat.zero_add,shift,shift]
    exact ⟨rfl,rfl⟩
  have z' : Pins (frame (wake (drift e) x) 533) 533 (frame z 533) := by
    intro i _ hi
    rw [wake_end a _ hi,Flash.tail,show z=shift (stock 0) (-7) by rfl,move,phase,
      Nat.zero_add,shift,stock,stock]
    exact bit.same (by omega)
  rw [(wake_edge a).unique h z' l,show run z t 0=frame z t (-↑t) by rw [frame,show -↑t+↑t=(0:Int) by omega],
    show z=shift (stock 0) (-7) by rfl,move,phase,Nat.zero_add,shift]
  congr 1
  omega

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Beat
