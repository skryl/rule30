import Rule30.CompassQueueFlareCoastPath

/-! At genuine generated launches the original age disappears
from the lower bound. This also allows different clocks and
placements for every input length. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Coast
open Fast (Clock)
open Pulse (Word)
open Ruler (frame)

variable (c : Clock) {s : Nat → Int} {p : Int} {w : Word} {u : Word}
    {k n : Nat}

theorem start (h : c.E=launch 0 w) (l : w.length≤k) : c.E≤2^(3*k) := by
  rw [h,formula,Nat.pow_zero,Nat.one_mul]
  exact Nat.le_trans (bounded w) (Nat.pow_le_pow_right (by decide) (by omega))

theorem later (h : c.E=launch 0 w) (l : w.length≤k)
    (e : c.E+n=launch (3*k) (true::u)) {m : Nat}
    (b : m≤6+8*body u) : m*(c.P*2^(3*k+1))≤2*(c.P*n) := by
  have f := Nat.mul_le_mul_left c.P (start c h l)
  have g := age c e (m:=m+1) (by omega)
  rw [Nat.succ_mul,Nat.pow_succ,←Nat.mul_assoc c.P] at g
  rw [Nat.pow_succ,←Nat.mul_assoc c.P]
  omega

theorem generated (h : c.E=launch 0 w) (l : w.length≤k)
    (e : c.E+n=launch (3*k) (true::u)) (a : Holds c.x s p (c.P*n)) :
    2*(c.P*n)<153*gap c s (3*k) (c.P*n)+45 := by
  have f := later c h l e (m:=6) (by omega)
  have g := boundary c a (3*k)
  omega

theorem generatedLong (h : c.E=launch 0 w) (l : w.length≤k)
    {b : Bool} (e : c.E+n=launch (3*k) (true::b::u)) (a : Holds c.x s p (c.P*n)) :
    6*(c.P*n)<323*gap c s (3*k) (c.P*n)+95 := by
  have f := later c h l e (m:=38) (by rw [body];omega)
  have g := boundary c a (3*k)
  omega

theorem separation (h : c.E=launch 0 w) (l : w.length≤k)
    (e : c.E+n=launch (3*k) (true::u)) {r : Int} {d : Nat}
    (a : Pair c.x r p 0 (c.P*n)) (b : c.tap (3*k+1)=r-1+↑d) :
    2*(c.P*n)<153*d+45 := by
  have f := later c h l e (m:=6) (by omega)
  have g := tap c (3*k+1) a b
  omega

theorem visible (h : c.E=launch 0 w) (l : w.length≤k)
    (e : c.E+n=launch (3*k) (true::u)) (a : Holds c.x s p (c.P*n))
    {y : Row} {v : Nat} {i : Int} (b : i<s (c.P*n)+↑v)
    (f : ∀ j : Int,j≠c.tap (3*k+1)+↑(c.P*n) → run c.x (c.P*n) j=y j)
    (g : run (run c.x (c.P*n)) v i≠run y v i) :
    2*(c.P*n)<306*v+45 := by
  have z := generated c h l e a
  have r : c.tap (3*k+1)+↑(c.P*n)≤i+↑v := by
    by_cases q : c.tap (3*k+1)+↑(c.P*n)≤i+↑v
    · exact q
    exact False.elim (g (light_cone fun j _ t => f j (by omega)))
  unfold gap at z
  omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Coast
