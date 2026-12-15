import Rule30.TwoSixValveDualPulse

/-!
Protect the actual comparator. Before the accepted tick, its
trailing clock site is strictly outside the disturbance cone.
All six target sites stay outside through the tick itself.
-/
namespace Rule30.Two.Six.Valve.Dual.Pulse
open Ray.Field (Board Calibrated)
open Track (Line Port Found First)
open Arithmetic (Tape)

variable {s : Board} {u : Port} {z : Line} {i b t k d : Nat} {goal : Tape}

theorem protected_tap (h : Calibrated s) (f : Found s (u.width+6) z)
    (a : 2*d+i<u.width) (l : k<t) :
    edit s (t-d) (z.sites i) k (z.sites (u.width-1))=actual s k (z.sites (u.width-1)) := by
  have y := gap h (show i≤u.width-1 by omega)
  rw [f.taps h (by omega),f.taps h (by omega)]
  apply west
  omega

theorem targets (h : Calibrated s) (f : Found s (u.width+6) z)
    (a : 2*d+i<u.width) (l : k≤t) (j : Fin 6) :
    edit s (t-d) (z.sites i) k (z.sites (u.width+j.val))=
    actual s k (z.sites (u.width+j.val)) := by
  have y := gap h (show i≤u.width+j.val by omega)
  rw [f.taps h (by omega),f.taps h (by omega)]
  apply west
  omega

theorem unchanged (h : Calibrated s) (f : Found s (u.width+6) z)
    (a : 2*d+i<u.width) (l : k≤t) :
    check (edit s (t-d) (z.sites i)) z u goal k=check (actual s) z u goal k := by
  have x : Track.pulse (fun r => edit s (t-d) (z.sites i) r (z.sites (u.width-1))) u.ref k=
      Track.pulse (fun r => actual s r (z.sites (u.width-1))) u.ref k :=
    Track.causal _ (fun _ _ e => protected_tap h f a (by omega))
  unfold check
  rw [x]
  simp only [targets h f a l]

theorem unchanged_first (h : Calibrated s) (f : Found s (u.width+6) z)
    (a : 2*d+i<u.width) (g : First (Track.check s z u 6 goal) b t) :
    First (check (edit s (t-d) (z.sites i)) z u goal) b t := by
  refine ⟨g.1,?_,?_⟩
  · rw [unchanged h f a (Nat.le_refl _),standard]
    exact g.2.1
  intro k y l
  rw [unchanged h f a (Nat.le_of_lt l),standard]
  exact g.2.2 k y l

theorem prior_work (h : Calibrated s) (f : Found s (u.width+6) z)
    (a : 2*d+i<u.width) (g : Track.launch u z b≤t) :
    z.now<t-d ∧ u.now+b+3<t-d ∧ u.now+u.ref.length<t-d := by
  have y := span h (n:=u.width+5) f
  unfold Track.launch at g
  omega

end Rule30.Two.Six.Valve.Dual.Pulse
