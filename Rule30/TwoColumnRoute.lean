import Rule30.TwoColumnTwinInput

/-!
A first halt preceded by visits to at most two running labels.
q is the label of the final instruction before HALT, r the possible
other running label. The unused part of the table is unrestricted.
-/
namespace Rule30.Two.Column.Path
open Reach
open Ray (Table Label State)
variable {m : Nat} {p : Table m} {q r : Label m} {s : State m} {h : Nat}

def stateAt (p : Table m) (s : State m) := iterateSource (step p) s

structure Route (p : Table m) (q r : Label m) (s : State m) (h : Nat) : Prop where
  first : First.atStep p s (h+1)
  last : (stateAt p s h).pc=q
  separate : q≠r
  visits : ∀ i, i≤h → (stateAt p s i).pc=q ∨ (stateAt p s i).pc=r

namespace Route

theorem after (a : Route p q r s (h+1)) : Route p q r (step p s) h where
  first := ⟨a.first.1,fun j l => a.first.2 (j+1) (by omega)⟩
  last := a.last
  separate := a.separate
  visits i l := a.visits (i+1) (by omega)

theorem here (a : Route p q r s h) : s.pc=q ∨ s.pc=r := a.visits 0 (by omega)

theorem running (a : Route p q r s h) : ¬stopped p s := a.first.2 0 (by omega)

theorem before (a : Route p q r s h) : ¬stopped p (stateAt p s h) := a.first.2 h (by omega)

theorem final (a : Route p q r s h) : stopped p (step p (stateAt p s h)) := by
  have e : ∀ v, step p (stateAt p v h)=stateAt p v (h+1) := by
    clear a
    induction h with
    | zero => exact fun _ => rfl
    | succ j ih => exact fun v => ih (step p v)
  rw [e]
  exact a.first.1

theorem changes (a : Route p q r s (h+1)) : step p s≠s := by
  intro e
  have b := a.after.first.1
  rw [e] at b
  exact a.first.2 _ (by omega) b

theorem twice (a : Route p q r s (h+2)) : step p (step p s)≠s := by
  intro e
  have b := a.after.after.first.1
  rw [e] at b
  exact a.first.2 _ (by omega) b

theorem leaves (a : Route p q r s h) (i : s.pc=r) : 0<h := by
  cases h with
  | zero => exact False.elim (a.separate ((show s.pc=q from a.last).symm.trans i))
  | succ => omega

private theorem absent {u : Label m} (e : ∀ v : State m, v.pc=u →
    (step p v).pc=u) (f : s.pc=u) (k : Nat) : (stateAt p s k).pc=u := by
  induction k generalizing s with
  | zero => exact f
  | succ _ ih => exact ih (e _ f)

theorem exitR (a : Route p q r s (h+1)) (i : s.pc=r)
    (g : ∀ v : State m, v.pc=r → (step p v).pc=(step p s).pc) :
    (step p s).pc=q := by
  rcases a.after.here with e|e
  · exact e
  have t := absent (p:=p) (fun v l => (g v l).trans e) i (h+1)
  exact False.elim (a.separate (a.last.symm.trans t))

theorem not_stuck (a : Route p q r s (h+1)) (i : s.pc=r)
    (g : (step p s).pc=r) (l : (step p s).x=s.x) (k : (step p s).y=s.y) : False := by
  apply a.changes
  rw [← i] at g
  calc
    _ = Config.mk (step p s).pc (step p s).x (step p s).y := rfl
    _ = _ := by rw [g,l,k]

end Route
end Rule30.Two.Column.Path
