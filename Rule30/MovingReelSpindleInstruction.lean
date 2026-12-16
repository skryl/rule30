import Rule30.MovingReelSpindleSpace

/-!
An increment or a conditional decrement consumes one installation.
The emitted letters give both banks, their inert positions and every
program label. A later instruction still needs a new installation.
-/
namespace Rule30.MovingReel.Spindle
open DoubleRelay.Bobbin
open Track.Twin
open Weave.Counter (Program)

variable {m i n : Nat} (p : Program (Fin m))
variable {s : Two.Config (Fin m)} {v w : List (Cell (Fin m))}

theorem input (w : List (Cell (Fin m))) (l : i≤w.length) :
    Spool.read (Spool.alphabet (symbols m)) (pass p w) (4*i+1)=(w[i]?).map some :=
  old _ w _ l

theorem injective (e : pass p v=pass p w) : v=w := by
  have h (i : Nat) (l : i≤v.length) (r : i≤w.length) : (v[i]?).map some=(w[i]?).map some := by
    rw [←input p v l,←input p w r,e]
  have d : v.length=w.length := by
    by_cases a : v.length<w.length
    · have g := h _ (Nat.le_refl _) (Nat.le_of_lt a)
      rw [List.getElem?_eq_none (Nat.le_refl _),List.getElem?_eq_getElem a] at g
      contradiction
    by_cases b : w.length<v.length
    · have g := h _ (Nat.le_of_lt b) (Nat.le_refl _)
      rw [List.getElem?_eq_none (Nat.le_refl _),List.getElem?_eq_getElem b] at g
      contradiction
    omega
  apply List.ext_getElem d
  intro i l r
  have g := h i (Nat.le_of_lt l) (Nat.le_of_lt r)
  rw [List.getElem?_eq_getElem l,List.getElem?_eq_getElem r] at g
  exact Option.some.inj (Option.some.inj g)

theorem physical (h : Holds s w) (l : budget w.length≤n) :
    output (symbols m) (pass p w) n=(advance p w).map some++[none] := by
  rw [pass,enough _ _ _ (Nat.le_trans (space p w) l),correct p h]

theorem sweeps (h : Holds s w) (l : budget w.length≤n) :
    output (symbols m) (pass p w) n=
      (iterateSource (Track.step (controller p)) w (duration p s)).map some++[none] := by
  rw [command p s w h,physical p h l]

theorem successor (h : Holds s w) (l : budget w.length≤n) (a : ¬Two.stopped p s) :
    ∃x,output (symbols m) (pass p w) n=x.map some++[none] ∧
      Holds (Two.step p s) x ∧ read x=some (Two.step p s) := by
  have g := (instruction p s w h a).1
  exact ⟨_,physical p h l,g,decode g⟩

theorem terminalOnly (h : Holds s w) (l : budget w.length≤n) :
    output (symbols m) (pass p w) n=[none] ↔ Two.stopped p s := by
  rw [physical p h l]
  constructor
  · intro f
    by_cases a : Two.stopped p s
    · exact a
    have g := occupied (instruction p s w h a).1
    cases e : advance p w with
    | nil => exact False.elim (g e)
    | cons x u => simp [e] at f
  intro a
  have g := (done p s w h a).step
  rw [advance,g]
  split <;> rfl

end Rule30.MovingReel.Spindle
