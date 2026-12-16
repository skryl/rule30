import Rule30.Locality
import Rule30.CouplerWindowRay

/-! At a first report after at least sixteen quiet ticks the
easternmost possible input has already been masked somewhere on
its path. Replacing that input and everything farther east cannot
change the report, even on a comparison copy. -/
namespace Rule30.Coupler
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Packet
open Ancestry
namespace Window

def SameThrough (x y : Row) (d : Int) := ∀ j≤d, y j=x j

variable {x y : Row} {b d : Int} {p n s t : Nat}

theorem SameThrough.atTime (h : SameThrough x y d) (n : Nat) :
    SameThrough (run x n) (run y n) (d-↑n) := by
  intro i l
  exact light_cone (fun j _ r => h j (by omega))

theorem SameThrough.mask (h : SameThrough x y d) (a : x d=true) :
    SameThrough (step x) (step y) d := by
  intro i hi
  rw [step,step,h _ hi,h _ (by omega)]
  by_cases u : i=d
  · rw [u,a]
    simp [localRule]
  rw [h _ (by omega)]

theorem edge (h : SameThrough x y (b+↑n)) (e : run y n (b+1) ≠ run x n (b+1)) :
    ZeroRay x b n := by
  intro i hi
  apply Bool.eq_false_iff.mpr
  intro a
  have g := h.atTime i
  rw [show b+↑n-↑i=b+↑(n-i:Nat) by omega] at g
  have u := (g.mask a).atTime (n-(i+1)) (b+1) (by omega)
  apply e
  rw [show n=i+1+(n-(i+1)) by omega,run_add y (i+1),run_add x (i+1)]
  exact u

theorem inactive (l : Lower x b p) (f : First x b (s+10)) (r : 6≤s) :
    ¬ZeroRay (run x s) b 10 := by
  have d := (synchronizes l f (by omega)).1
  have a : Quiet x b (s-3) := fun i u => f.2 i (by omega)
  have h : Lower (run x (s-3)) b 11 := (wall l a).phase (by omega)
  have q : Quiet (run x (s-3)) b 12 := by
    intro i u
    rw [←run_add]
    exact f.2 _ (by omega)
  rw [show s=s-3+3 by omega,run_add]
  exact blocked h q

theorem cutoff (l : Lower x b p) (f : First x b (s+10)) (r : 6≤s)
    (h : SameThrough (run x s) y (b+10)) :
    First y b 10 := by
  have a : run y 10 (b+1)=run (run x s) 10 (b+1) := by
    apply Classical.byContradiction
    intro k
    exact inactive l f r (edge h k)
  constructor
  · rw [hit,h.atTime 10 _ (by omega),a,←run_add]
    exact f.1
  intro i u
  rw [hit,h.atTime i _ (by omega),h.atTime i _ (by omega),←run_add]
  exact f.2 _ (by omega)

theorem cannot_veto (l : Lower x b p) (f : First x b (s+n))
    (r : 16≤s+n) (d : 10≤n) (h : SameThrough (run x s) y (b+↑n)) :
    First y b n := by
  have a : SameThrough (run x (s+(n-10))) (run y (n-10)) (b+10) := by
    have g := h.atTime (n-10)
    rw [show b+↑n-↑(n-10:Nat)=b+10 by omega] at g
    rw [run_add]
    exact g
  have q : Quiet y b (n-10) := by
    intro i u
    rw [hit,h.atTime i _ (by omega),h.atTime i _ (by omega),←run_add]
    exact f.2 _ (by omega)
  rw [show n=n-10+10 by omega,from_now q]
  exact cutoff l (by rwa [show s+(n-10)+10=s+n by omega]) (by omega) a

end Window
end Rule30.Coupler
