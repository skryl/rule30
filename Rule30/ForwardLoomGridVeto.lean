import Rule30.ForwardLoomGridHistory

/-! Changing only the true empty cell erases every empty parse.
Replacing any part above this low cell cannot restore the alarm. -/
namespace Rule30.ForwardLoom.Grid
open Rotor.Front.Pair.Compass.Queue.Flare (rings)
open Rotor.Front.Pair.Compass.Queue.Flare.Copy renaming flip → invert
open Rotor.Front.Pair.Compass.Queue.Flare.Column.Heartbeat (pulse)
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
open Rotor.Front.Pair.Compass.Queue (launch)
open Spark (tap Gate)

def edit (n i : Nat) := invert (release n i i) (key n i)
def altered (n i : Nat) : Row := fun r => edit n i (r+↑(ticks n i))

variable (n : Nat) {i : Nat}

theorem one (i : Nat) (z : Int) : edit n i z≠release n i i z ↔ z=key n i := by
  rw [edit,invert];split <;> simp_all

theorem rightmost (h : i≤n) :
    let c := clock n i i
    Rightmost (altered n i) (c.row (age n i)) (tap c (index n i)) := by
  let c := clock n i i
  have g (z : Int) : c.row (age n i) z=release n i i (z+↑(ticks n i)) := by
    have b : c.P*age n i=ticks n i := by rw [show c.P=_ from period n i i,←timing n h]
    rw [Clock.row,Ruler.frame,b,release,encoded n h h]
  have p : tap c (index n i)+↑(ticks n i)=key n i := located n i i
  refine ⟨?_,?_⟩
  · rw [altered,g,p]
    exact (one n i _).mpr rfl
  intro z l
  rw [altered,g]
  apply Classical.byContradiction
  intro u
  have a := (one n i _).mp u
  change tap c (index n i)<z at l
  omega

theorem scheduled (h : i≤n) : (clock n i i).E+age n i=launch (3*index n i) [] := by
  rw [Rotor.Front.Pair.Compass.Queue.vacant]
  exact arrival n h

theorem erased (h : i≤n) (k : Nat) : (clock n i i).parse (altered n i) k []=false := by
  let c := clock n i i
  have m := rightmost n h
  apply Bool.eq_false_iff.mpr
  intro a
  have u := Glass.address (scheduled n h) a (fun r l =>
    m.2 _ (Int.lt_trans (c.decrease (3*index n i+1)) l))
  subst k
  have g := localAt n h i (Nat.le_refl _)
  exact m.1 ((g _ _ a).trans (g.fired (scheduled n h)).symm)

theorem suppress (h : i≤n) {y : Row}
    (a : ∀z<key n i,y z=release n i i z) (e : y (key n i)=false) :
    ¬rings y ∧ ∀u,Gate.patched (code.row (matched n i)) y (ticks n i) u 2=pulse u :=
  (opening n h h).suppress a e

end Rule30.ForwardLoom.Grid
