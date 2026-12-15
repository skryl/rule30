import Rule30.DoubleTapeSealEnd

/-! A uniformly bounded gap to a later controller opening rules out every
early detector hit. A terminal trit gives one common exterior for all programs. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Seal
open Ruler Routing.Op Two.Feedback.Control
set_option Elab.async false

variable {x : Row} {t n w : Nat}

theorem bound (f : Valid w) (dates : Nat → Nat) (z : dates 0=0)
    (b : ∀ i<n, dates (i+1)≤dates i+9292)
    (start : ∀ i≤n, Fits (run x (dates i)) (-287) 285 w)
    (a : alarm.fires (run x t)) : dates n≤t := by
  have e (i : Nat) (l : i≤n) : dates i≤t := by
    induction i with
    | zero => rw [z];omega
    | succ i ih =>
      have lo := ih (by omega)
      apply Decidable.byContradiction
      intro bad
      have d := start (i+1) l
      rw [show dates (i+1)=t+(dates (i+1)-t) by omega,run_add] at d
      have z := b i l
      exact away a d f (by omega)
  exact e n (by omega)

@[irreducible] def size (r t : Nat) := (↑r-Three.Report.End.cut t).toNat

theorem linear (r t : Nat) :
    51*t/5+6104+r≤size r t ∧ size r t≤51*t/5+6185+r := by
  unfold size Three.Report.End.cut Three.Report.End.steps
  omega

def encode (r : Nat) (row : List Bool → Row) (erase : List Bool → Nat) : Encoding where
  left := Three.Report.End.west
  right := ⟨[false],by decide⟩
  start w := Three.Report.End.cut (erase w)
  data w := List.ofFn fun i : Fin (size r (erase w)) =>
    row w (Three.Report.End.cut (erase w)+i.val)

theorem physical {r : Nat} {row : List Bool → Row} {erase : List Bool → Nat}
    (w : List Bool) (blank : ∀ j : Int, ↑r≤j → row w j=false)
    (endRun : let y := run (row w) (erase w)
              Three.Down y Three.Finish.last ∧ ∃ s, Three.Mode y s) :
    (encode r row erase).row w=row w := by
  funext j
  simp only [Encoding.row,encode,List.length_ofFn]
  split
  · obtain ⟨d,_,h⟩ := endRun
    exact Three.Report.End.fixed d h (by assumption)
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn]
    congr 1;omega
  rw [blank _ (by unfold size at *;omega)]
  simp [Period.read]

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Seal
