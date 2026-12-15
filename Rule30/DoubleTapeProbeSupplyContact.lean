import Rule30.DoubleTapeProbeRipple

/-! The last equality before two paths finish with different bits
on ray j. At that equality the actual local ORs disagree. Either
active input can fire the same update on the inactive path. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank.Counter.Supply
open Ruler
set_option Elab.async false

def gate (x : Row) (j : Int) := x (j+1) || x (j+2)

def last (x y : Row) (j : Int) : Nat → Nat
  | 0 => 0
  | t+1 => if frame x t j=frame y t j then t else last x y j t

structure Contact (x y : Row) (j : Int) (t u : Nat) : Prop where
  before : u<t
  same : frame x u j=frame y u j
  active : gate (frame x u) j≠gate (frame y u) j
  split : ∀ s, u<s → s≤t → frame x s j≠frame y s j

variable {x y : Row} {j : Int} {t u : Nat}

theorem update (x : Row) (s : Nat) (j : Int) :
    frame x (s+1) j=(frame x s j ^^ gate (frame x s) j) := by
  rw [Ruler.add,Rotor.tick]
  rfl

theorem last.correct (e : x j=y j) (d : frame x t j≠frame y t j) :
    Contact x y j t (last x y j t) := by
  induction t with
  | zero => rw [Ruler.origin,Ruler.origin] at d;contradiction
  | succ t ih =>
    rw [last]
    split
    next q =>
      refine ⟨by omega,q,?_,fun s lo hi => by rw [show s=t+1 by omega];exact d⟩
      intro f
      exact d (by rw [update,update,q,f])
    next q =>
      have c := ih q
      refine ⟨by have := c.before;omega,c.same,c.active,?_⟩
      intro s lo hi
      by_cases z : s=t+1
      · subst s;exact d
      exact c.split s lo (by omega)

theorem Contact.symm (c : Contact x y j t u) : Contact y x j t u :=
  ⟨c.before,c.same.symm,Ne.symm c.active,fun s l h => Ne.symm (c.split s l h)⟩

theorem Contact.pin (c : Contact x y j t u) (low : gate (frame x u) j=false) :
    ∃ i, (i=j+1 ∨ i=j+2) ∧ frame x u i=false ∧ frame y u i=true ∧
      frame (flip (frame x u) i) 1 j=frame y (u+1) j ∧
      frame x (u+1) j=frame x u j ∧ frame y (u+1) j= !frame x u j := by
  have high := c.active
  rw [low] at high
  have on := (show ∀ v : Bool, false≠v → v=true by decide) _ high
  have l := Bool.or_eq_false_iff.mp low
  have h := Bool.or_eq_true_iff.mp on
  have a := c.same
  rw [update,update,on,low,a]
  rcases h with q|q
  · refine ⟨j+1,Or.inl rfl,l.1,q,?_,Bool.xor_false _,?_⟩
    · rw [Rotor.tick,flip,if_neg (by omega),flip,if_pos rfl,l.1,a]
      simp
    cases frame y u j <;> decide
  refine ⟨j+2,Or.inr rfl,l.2,q,?_,Bool.xor_false _,?_⟩
  · rw [Rotor.tick,flip,if_neg (by omega),flip,if_neg (by omega),
      flip,if_pos rfl,l.2,a]
    simp
  cases frame y u j <;> decide

/-- An intervention on the just-written cell selects the other
path's answer for the whole remainder of the observation. -/
theorem Contact.retain (c : Contact x y j t u) (s : Nat) (lo : u<s) (hi : s≤t) :
    let z := frame (flip (frame x (u+1)) j) (s-(u+1))
    Rightmost z (frame x s) j ∧ z j=frame y s j := by
  have r : Rightmost (flip (frame x (u+1)) j) (frame x (u+1)) j :=
    ⟨(flip.single ..).mpr rfl,fun _ h => if_neg (by omega)⟩
  have g := Ruler.front r (s-(u+1))
  rw [←Ruler.add x,Nat.add_sub_of_le lo] at g
  exact ⟨g,(show ∀ a b d : Bool, a≠b → b≠d → a=d by decide) _ _ _ g.1 (c.split s lo hi)⟩

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank.Counter.Supply
