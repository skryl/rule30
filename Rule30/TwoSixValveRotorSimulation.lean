import Rule30.TwoSixValveRotorShort

/-!
A step-by-step relation for the moving frame. Its configuration
readout is unique given the current row and one of four phases.
The detector alone needs neither the phase nor a width argument.
-/
namespace Rule30.Two.Six.Valve.Rotor
open Ruler (frame)

def View (c : Ray.State 5) (r : Row) :=
  ∃ u x y w n, Installed u x y w ∧ Running x y n ∧
    c=state x y n ∧ r=frame u (date w n)

variable {c : Ray.State 5} {r : Row}

theorem init (x y : Nat) : View (start x y) (encoder.row (input x y)) := by
  rw [physical]
  refine ⟨_,x,y,_,0,ready x y,Or.inr (by decide),rfl,?_⟩
  rw [show date (width x y) 0=0 by simp [date,atTime,phase],Ruler.origin]

theorem View.read (g : View c r) : ∃ t, Checkpoint t ∧ Shows r t c := by
  obtain ⟨_,_,_,_,_,h,e,rfl,rfl⟩ := g
  exact ⟨_,(current e).1,h.snapshot e⟩

theorem View.finished (g : View c r) : detector.fires r ↔ Two.stopped program c := by
  obtain ⟨_,_,_,_,_,h,e,rfl,rfl⟩ := g
  exact h.finish e

theorem View.advance (g : View c r) (a : ¬ Two.stopped program c) :
    ∃ k, 0<k ∧ View (Two.step program c) (frame r k) ∧
      ∀ j<k, ¬detector.fires (frame r j) := by
  obtain ⟨u,x,y,w,n,h,f,rfl,rfl⟩ := g
  let k := date w (n+1)-date w n
  have l := later w n
  have e := next f a
  refine ⟨k,by unfold k;omega,?_,?_⟩
  · refine ⟨_,_,_,_,n+1,h,e,(Log.next_step ..).symm,?_⟩
    rw [←Ruler.add,show date w n+k=date w (n+1) by unfold k;omega]
  intro j q
  rw [←Ruler.add]
  exact h.quiet e (by unfold k at q;omega)

theorem exact (x y t : Nat) :
    detector.fires (frame (encoder.row (input x y)) t) ↔ 0<x ∧ y=0 ∧ t%64=7 := by
  rw [physical,(ready ..).head.alarm]
  simp [positive]

theorem seven (x y t : Nat) :
    short.fires (frame (encoder.row (input x y)) t) ↔ 0<x ∧ y=0 ∧ t%64=7 := by
  rw [physical,(ready ..).head.short]
  simp [positive]

end Rule30.Two.Six.Valve.Rotor
