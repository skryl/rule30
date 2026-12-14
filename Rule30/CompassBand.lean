import Rule30.CompassPins

/-!
After the remote operation its whole recovered memory can be used
immediately. For example, two raw cells and the result operate a
second gate at the very next tick. With the exterior chosen to be
period-101 stock a complete train executes every common period.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Ribbon
open Ruler

def changed (x : Row) (b : Bool) : Row := fun j =>
  if j=0 then x 0 ^^ (x 1 && b) else x j

variable {x : Row} {s n : Nat} {b : Bool}

/-- Each future light cone supported on the recovered strip and the
two near gate cells sees only the original data with the target updated. -/
theorem Outcome.reuse (h : Outcome x s n b) (u : Nat) (j : Int)
    (lo : -(n:Int)≤j) (hi : j+2*u≤1) :
    frame x (s+u) j=frame (changed x b) u j := by
  rw [add,frame,frame]
  apply light_cone
  intro i li ri
  by_cases z : i=0
  · rw [z,changed,if_pos rfl,h.target]
  rw [changed,if_neg z]
  by_cases a : i=1
  · rw [a,h.control]
  exact h.memory _ (by omega) (by omega)

theorem Outcome.second (h : Outcome x s n b) (wide : 2≤n) :
    run x (s+1) (↑s-1)=(x (-2) ^^ (x (-1) || (x 0 ^^ (x 1 && b)))) := by
  have e := h.reuse 1 (-2) (by omega) (by omega)
  rw [Rotor.tick,frame,show (-2:Int)+↑(s+1:Nat)=↑s-1 by omega] at e
  exact e

namespace Train

def period (p : List Stage) := 101*2^(width p+1)

theorem compile.reset (p : List Stage) (b : Bool) (t : Nat)
    (j : Int) (lo : -↑(width p)≤j) :
    frame (compile p b (bed 0)) (t+period p) j=frame (compile p b (bed 0)) t j := by
  let y := compile p b (bed 0)
  have top (i : Int) (hi : 0<i) : frame y 101 i=y i := by
    have q (j : Int) (hj : i≤j) : y j=bed 0 j := exterior _ _ _ _ (by omega)
    rw [same q _ _ (Int.le_refl _),bed.row,q _ (Int.le_refl _)]
    apply bit.same
    omega
  have tail (i : Int) (hi : i<0) :
      Cascade.frame y 0 (0+101) i=Cascade.frame y 0 0 i := by
    have h := top (-i) (by omega)
    simpa [Cascade.frame,frame,run,Int.sub_eq_add_neg,Int.add_comm] using h
  have e := Cascade.repeat_from_tail y 0 0 101 tail (width p+1) t (-j) (by omega)
  simpa [period,Cascade.frame,frame,y,Int.sub_eq_add_neg,Int.add_comm] using e

/-- Identical execution on the same moving rays at every period. -/
theorem compile.repeat (p : List Stage) (b : Bool) (i : Nat) :
    frame (compile p b (bed 0)) (cost p+period p*i) (-↑(width p))=value p b := by
  induction i with
  | zero =>
    rw [Nat.mul_zero,Nat.add_zero,frame,show -↑(width p)+(cost p:Int)=↑(cost p)-↑(width p) by omega]
    exact final _ _ _
  | succ i ih =>
    rw [Nat.mul_succ,←Nat.add_assoc,reset _ _ _ _ (Int.le_refl _),ih]

end Train
end Rule30.Rotor.Front.Pair.Compass.Ribbon
