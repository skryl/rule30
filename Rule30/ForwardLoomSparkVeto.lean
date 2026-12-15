import Rule30.ForwardLoomSparkHistory
import Rule30.ForwardLoomGlassEdit

/-! Remove only the cell carrying the empty parse. The edited
diagnostic has no empty parse at any address and its stationary
column from the original start is restored permanently. -/
namespace Rule30.ForwardLoom.Spark.Source
open Rotor.Front.Pair.Compass.Queue.Flare (rings)
open Rotor.Front.Pair.Compass.Queue.Flare.Copy renaming flip → invert
open Rotor.Front.Pair.Compass.Queue.Flare.Column.Heartbeat (pulse)
open Rotor.Front.Pair.Compass.Queue.Fast (Clock precision)
open Rotor.Front.Pair.Compass.Queue (launch)
open Rotor.Front.Pair.Compass.Pulse (Word)

variable (n : Nat)
def entry := launch 0 (full n)
def edit := invert (release n (full n)) (key n)
def altered : Row := fun i => edit n (i+↑(ticks n))

theorem one (i : Int) : edit n i≠release n (full n) i ↔ i=key n := by
  rw [edit,invert];split <;> simp_all

theorem rightmost :
    let c := reader n (full n)
    Rightmost (altered n) (c.row (age n)) (tap c (index n)) := by
  let c := reader n (full n)
  have g (i : Int) : c.row (age n) i=release n (full n) (i+↑(ticks n)) := by
    rw [Clock.row,Ruler.frame,show c.P=16*rate n from period ..]
    rw [release,encoded n (full n) (width n (Nat.le_refl _))]
    rfl
  have h : tap c (index n)+↑(ticks n)=key n := located n _
  refine ⟨?_,?_⟩
  · rw [altered,g,h]
    exact (one n _).mpr rfl
  intro i l
  rw [altered,g]
  apply Classical.byContradiction
  intro u
  have a := (one n _).mp u
  change tap c (index n)<i at l
  omega

theorem scheduled : (reader n (full n)).E+age n=launch (3*index n) [] := by
  rw [Rotor.Front.Pair.Compass.Queue.vacant]
  exact arrival n

theorem erased (k : Nat) : (reader n (full n)).parse (altered n) k []=false := by
  let c := reader n (full n)
  have m := rightmost n
  apply Bool.eq_false_iff.mpr
  intro a
  have u := Glass.address (scheduled n) a (fun r h =>
    m.2 _ (Int.lt_trans (c.decrease (3*index n+1)) h))
  subst k
  have g := localAt n (entry n) (Nat.le_refl _)
  exact m.1 ((g _ _ a).trans (g.fired (scheduled n)).symm)

theorem veto :
    ¬rings (edit n) ∧ ∀u,Gate.patched (code.row (full n)) (edit n) (ticks n) u 2=pulse u :=
  (opening n _ (width n (Nat.le_refl _))).veto ((pin n (Nat.le_refl _)).mpr rfl)

theorem suppress {y : Row}
    (a : ∀i<key n,y i=release n (full n) i) (e : y (key n)=false) :
    ¬rings y ∧ ∀u,Gate.patched (code.row (full n)) y (ticks n) u 2=pulse u :=
  (opening n _ (width n (Nat.le_refl _))).suppress a e

end Rule30.ForwardLoom.Spark.Source
