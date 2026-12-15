import Rule30.CompassBellCrestScopeRead

/-!
Sound finite passive reconstruction of any live comparison:
the complete encoded word and the elapsed number of periods.
The two fixed detectors need no access to this observer.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Scope
open Pulse (Word)
open Plan.Target (window)

def view (x : Row) (R : Nat) : Row :=
  let a := (window x R).toArray
  fun j => a[(j+↑R).toNat]?.getD false

theorem viewed (x : Row) (R : Nat) : Match (view x R) x R := by
  intro j l u
  have p : (j+↑R).toNat<(window x R).length := by
    rw [window,List.length_ofFn];omega
  simp only [view,List.getElem?_toArray,List.getElem?_eq_getElem p,Option.getD_some]
  simp only [window,List.getElem_ofFn,show (↑(j+↑R).toNat:Int)-↑R=j by omega]

theorem decode (x : Row) (R : Nat) :
    recover (window x R)=seek (view x R) R (R/1430+1) := by
  have u : (window x R).length/2=R := by rw [window,List.length_ofFn];omega
  simp only [recover,u,view]

variable {w : Word} {k : Nat}

theorem sound (h : Live w k) (R : Nat) :
    recover (window (scene w k) R)=some (w,k) ∨ recover (window (scene w k) R)=none := by
  rw [decode]
  exact seekSound h (viewed _ _) _

theorem complete (h : Live w k) {R : Nat} (l : radius w k≤R) :
    recover (window (scene w k) R)=some (w,k) := by
  rw [decode]
  exact seekComplete h (viewed _ _) l (by unfold radius at l;omega)

theorem certificate (h : Live w k) :
    (∀ R, recover (window (scene w k) R)=some (w,k) ∨
          recover (window (scene w k) R)=none) ∧
    (∀ R≥703+287*w.length+1430*k, recover (window (scene w k) R)=some (w,k)) :=
  ⟨sound h,fun _ l => complete h l⟩

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Scope
