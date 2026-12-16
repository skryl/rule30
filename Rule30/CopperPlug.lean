import Rule30.CopperLate
import Rule30.DoubleTapeCycles

/-! Fit a prescribed Canal half-line to any unmodified upper
trajectory at any prescribed date. The preparation is determined
by the upper row, the cut and the date. -/
namespace Rule30.Copper
open Rotor.Front.Pair.Compass
open DoubleTape (attach)
open Ruler (frame)

def mount (x y : Row) (r : Int) (T : Nat) : Nat → Row
  | 0 => x
  | n+1 =>
    let z := mount x y r T n
    let i := r-↑(n+1:Nat)
    attach z z i (y i ^^ (z i ^^ frame z T i))

def stitch (x y : Row) (r : Int) (T : Nat) : Row :=
  fun i => mount x y r T (r-i).toNat i

variable (x y : Row) (r : Int) (T : Nat)

theorem upper (i : Int) (h : r≤i) : stitch x y r T i=x i :=
  by rw [stitch,show (r-i).toNat=0 by omega];rfl

theorem stable (n : Nat) (i : Int) (h : r-↑n≤i) :
    stitch x y r T i=mount x y r T n i := by
  induction n with
  | zero =>
    rw [upper _ _ _ _ _ (by omega)]
    rfl
  | succ n ih =>
    by_cases a : i=r-↑(n+1:Nat)
    · rw [stitch,show (r-i).toNat=n+1 by omega]
    rw [ih (by omega),mount,attach,if_pos (by omega)]

theorem lower (i : Int) (h : i<r) : frame (stitch x y r T) T i=y i := by
  let n := (r-i).toNat
  have e := Ruler.same (a:=i) (fun j hj => stable x y r T n j (by unfold n;omega))
    T i (Int.le_refl i)
  rw [e,show n=(r-i).toNat-1+1 by unfold n;omega,mount,
    show r-↑((r-i).toNat-1+1:Nat)=i by omega,attach.response]
  exact (show ∀ a b : Bool, (a ^^ b ^^ b)=a by decide) _ _

def plug := stitch x (Coupler.install (r-31) true) r T

def port := r-31+↑T

theorem fit :
    Coupler.Panel (run (plug x r T) T) (port r T) ∧
    run (plug x r T) T (port r T+31)=frame x T r := by
  have m : Coupler.Panel (frame (plug x r T) T) (r-31) :=
    (Coupler.panel (r-31) true).free (fun i h => lower x _ _ _ i (by omega))
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i
    rw [port,show r-31+↑T-↑i=r-31-↑i+↑T by omega]
    exact m.1 i
  · intro i h
    rw [port,show r-31+↑T+1+↑i=r-31+1+↑i+↑T by omega]
    exact m.2 i h
  rw [port,show r-31+↑T+31=r+↑T by omega]
  exact Ruler.same (upper x _ r T) T r (Int.le_refl _)

end Rule30.Copper
