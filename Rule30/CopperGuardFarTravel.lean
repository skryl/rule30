import Rule30.CopperGuardFarUniform
import Rule30.Front
/-! Information travels east across an arbitrary changing
medium. A pair of runs distinguishes the launch exactly at the
light cone. A detector on one run has no such reference. -/
namespace Rule30.Copper.GuardFar
open Rotor.Front.Pair.Compass.Queue.Flare
open Coupler.Wicket (Ready Low FirstLow Gate fire before)
set_option maxRecDepth 8192
set_option Elab.async false
set_option maxHeartbeats 430000
open Coupler.Wicket (veto inhibited firstLow)
open Coupler.Wicket.Compact (Survives width transfer limit Same)
open Center.Reverse (word)
open Mill (slide slideRun slideWord)

variable {f : Test} {x E : Row} {a i : Int} {t k n : Nat}

def Watches (i : Int) (f : Test) :=
  ∀x t, f x t → ∀y, View x y i t → f y t

theorem ray (e : FirstLow x a k) (t : Nat) :
    Rightmost (run x (11*k+t)) (run (veto (run x (11*k)) a) t) (a+3+↑t) := by
  have h : Rightmost (run x (11*k)) (veto (run x (11*k)) a) (a+3) := by
    constructor
    · have l := e.1
      rw [Low] at l
      rw [veto,if_pos rfl,l];decide
    intro j p
    rw [veto,if_neg (by omega)]
  rw [run_add]
  exact h.after _

theorem arrival (e : FirstLow x a k) (n : Nat) :
    let y := veto (run x (11*k)) a
    let i := a+3+↑n
    run x (11*k+n) i≠run y n i ∧
      ∀t<n,∀j≥i, run x (11*k+t) j=run y t j :=
  ⟨(ray e n).1,fun u l j h => (ray e u).2 _ (by omega)⟩

theorem paired (a : Int) (x : Row) (n : Nat) :
    let y := plant a x
    let z := veto y a
    let i := a+3+↑n
    Ready y a ∧ FirstLow y a 0 ∧ Ready z a ∧ ¬Low z a 0 ∧
    run y n i≠run z n i ∧
      ∀t<n,∀j≥i,run y t j=run z t j := by
  obtain ⟨p,g⟩ := release a x
  obtain ⟨r,s⟩ := inhibited p g.1
  exact ⟨p,g,r,s,by simpa only [Nat.mul_zero,Nat.zero_add,run] using arrival g n⟩

theorem latency (e : FirstLow x a k) (o : Watches i f) (g : f (run x (11*k)) t)
    (l : ¬f (veto (run x (11*k)) a) t) : i≤a+3+↑t := by
  apply Int.le_of_not_gt
  intro v
  apply l
  apply o _ t g
  intro u r j w
  rw [←run_add]
  exact (ray e u).2 j (by omega)

end Rule30.Copper.GuardFar
