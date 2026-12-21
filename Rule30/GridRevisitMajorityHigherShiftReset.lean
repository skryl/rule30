import Rule30.GridRevisitMajorityHigherShiftMotion

/-!
Restore the *actual output pair* of a failed transition, without
touching the incoming cells or any other part of the row. A
single-cell replacement at that pair can be masked by the OR.
-/
namespace Rule30.Grid.Revisit.Majority.Higher.Shift
open Diagonal.Packets (readAt)
open HiddenTile.Relay (put)
set_option Elab.async false

variable {x : Row} {p j : Int} {b : Bool} {f : Diagonal.Tape} {r t : Nat}

def changePair (x : Row) (j : Int) (c d : Bool) := put (put x j c) (j+1) d

theorem changed (x : Row) (j : Int) (c d : Bool) :
    changePair x j c d j=c ∧ changePair x j c d (j+1)=d ∧
      ∀i,i≠j → i≠j+1 → changePair x j c d i=x i := by
  simp (disch := omega) only [changePair,put,if_neg,ite_true, true_and]
  intro i u v
  rw [if_neg v,if_neg u]

theorem Motion.replace (h : Motion x j b r f) (c d : Bool) :
    Motion (changePair x j c d) j (c || d) r f := by
  obtain ⟨a,e,g⟩ := changed x j c d
  refine ⟨by rw [a,e],?_⟩
  have eq (i : Int) (t : Nat) (l : i+t<j) :
      run (changePair x j c d) t i=run x t i := by
    apply light_cone
    intro w _ u
    exact g _ (by omega) (by omega)
  funext t
  rw [←h.incoming,readAt,readAt,eq _ _ (by omega),eq _ _ (by omega)]

theorem Entry.replaced (h : Entry x p b (stage r f)) (c d : Bool)
    (l : 0<t) (e : t≤r) :
    let y := run x 1
    let z := changePair y (p+1) c d
    (y (p+1),y (p+2))=(b,b) ∧
      (run z t (p+1-↑t),run z t (p+1-↑t+1))=(false,phase (c || d) t) :=
  ⟨h.pulse,(h.motion.replace c d).output l e⟩

end Rule30.Grid.Revisit.Majority.Higher.Shift
