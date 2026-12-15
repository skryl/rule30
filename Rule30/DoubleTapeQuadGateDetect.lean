import Rule30.DoubleTapeQuadGate

/-!
The alarm covers a finite lower interval and two state bits.
No spurious match is possible between successive guarded sites.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Quad.Gate
open Ruler Routing.Op Watch
set_option Elab.async false

def pattern (n : Nat) (j : Int) :=
  if j< -2 then start true n Watch.blank (j+2) else (raw 0).testBit (j+2).toNat
def alarm (n : Nat) := window (pattern n) (width n+2) (by omega)

variable {n i t u : Nat} {x y : Row} {q r : State} {b c : Bool}

theorem fires : (alarm n).fires x ↔ Begin n true x 0 := by
  rw [alarm,window_iff]
  constructor
  · intro e
    have z : Fits x (-2) 2 (raw 0) := by
      intro j hi
      rw [e _ (by omega) (by omega),pattern,if_neg (by omega),
        show (-2+↑j+2:Int).toNat=j by omega]
    refine ⟨?_,z,?_⟩
    case refine_2 => rw [show age 0=0 by rfl,Ruler.origin];exact z
    intro j lo hi
    rw [shift,e _ (by omega) (by omega),pattern,if_pos (by omega),
      show j+ -2+2=j by omega]
  rintro ⟨a,d⟩ j lo hi
  unfold pattern
  split
  · have e := a (j+2) (by omega) (by omega)
    rwa [shift,show j+2+ -2=j by omega] at e
  have e := d.now (j+2).toNat (by change _<2;omega)
  rwa [show (-2:Int)+↑(j+2).toNat=j by omega] at e

theorem Begin.mark (h : Begin n b x q) : (alarm n).fires x ↔ b=true ∧ q=0 := by
  rw [fires]
  constructor
  · intro a
    have u := h.first.1.unique a.first.1
    have v : b=true := by
      cases b
      · exact absurd (congrFun u 0) (by decide)
      rfl
    exact ⟨v,(h.first.unique a.first).1⟩
  rintro ⟨rfl,rfl⟩
  exact h

theorem Begin.exact (a : Begin n b x q) (g : Begin n c (run x u) r)
    (l : u≤6660*n+1) (s : t<u) :
    (alarm n).fires (run x t) ↔ t=0 ∧ b=true ∧ q=0 := by
  by_cases f : t=0
  · subst t
    simp only [run,a.mark,true_and]
  refine iff_of_false ?_ (fun p => f p.1)
  intro p
  have e := fires.mp p
  by_cases j : t≤3330*n
  · exact f (a.gap e.first j)
  have h : Site (run (run x t) (u-t)) (arm c) r := by
    rw [←run_add,show t+(u-t)=u by omega]
    exact g.first
  have u := e.gap h (by omega)
  omega

theorem Begin.earlier (g : Begin n b (run x u) q) (s : t<u) (l : u≤3330*n) :
    ¬(alarm n).fires (run x t) := by
  intro h
  have a : Site (run (run x t) (u-t)) (arm b) q := by
    rw [←run_add,show t+(u-t)=u by omega]
    exact g.first
  have y := (fires.mp h).gap a (by omega)
  omega

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Quad.Gate
