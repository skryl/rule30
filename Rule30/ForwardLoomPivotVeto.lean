import Rule30.ForwardLoomPivotHistory

/-! All strict inequalities open on an unaligned singleton. On
equality a one-cell change removes every empty parse as well as
the missing beat proved in veto. -/
namespace Rule30.ForwardLoom.Pivot
open Rotor.Front.Pair.Compass.Queue.Flare.Copy renaming flip → invert
open Rotor.Front.Pair.Compass.Queue.Fast (Clock precision)
open Rotor.Front.Pair.Compass.Queue (launch)
open Rotor.Front.Pair.Compass.Pulse (Word)
open Spark (tap)

variable (n : Nat) {s : Bits} {i j : Nat}
def edit (i : Nat) (s : Bits) := invert (release n i i s) (pin n i (pre s))
def altered (i : Nat) (s : Bits) : Row := fun r => edit n i s (r+↑(ticks n i (pre s)))

theorem one (i : Nat) (s : Bits) (r : Int) :
    edit n i s r≠release n i i s r ↔ r=pin n i (pre s) := by
  rw [edit,invert];split <;> simp_all

theorem rightmost (h : valid n i s) (l : i≤n) :
    let c := active n i i s
    Rightmost (altered n i s) (c.row (age n i (pre s))) (tap c (index n)) := by
  let c := active n i i s
  have g (r : Int) : c.row (age n i (pre s)) r=
      release n i i s (r+↑(ticks n i (pre s))) := by
    rw [Clock.row,Ruler.frame,show c.P=period n from pace n i (pre s) (tail n i i)]
    rw [release,installed n h l l,wrapped];rfl
  have p : tap c (index n)+↑(ticks n i (pre s))=pin n i (pre s) :=
    position n i _ _ (width n h) l
  refine ⟨?_,?_⟩
  · rw [altered,g,p];exact (one n i s _).mpr rfl
  intro r d
  rw [altered,g]
  apply Classical.byContradiction
  intro u
  have a := (one n i s _).mp u
  change tap c (index n)<r at d
  omega

theorem erased (h : valid n i s) (l : i≤n) (k : Nat) :
    (active n i i s).parse (altered n i s) k []=false := by
  let c := active n i i s
  have m := rightmost n h l
  have e : c.E+age n i (pre s)=launch (3*index n) [] := legal n h l
  apply Bool.eq_false_iff.mpr
  intro a
  have u := Glass.address e a (fun r f =>
    m.2 _ (Int.lt_trans (c.decrease (3*index n+1)) f))
  subst k
  have g := light n i (pre s) (tail n i i) (width n h) l (Nat.le_refl _)
  exact m.1 ((g _ _ a).trans (g.fired e).symm)

theorem ghost (h : valid n i s) (l : i≤n) (b : j<i) :
    let c := active n i j s
    c.parse (c.row (age n i (pre s))) (order n i j) [true]=true := by
  obtain ⟨z,e,g⟩ := logical n h l b
  dsimp only
  rw [Clock.parse,Clock.test,Rotor.Front.Pair.Compass.Queue.formula (order n i j) [true],precision]
  change (launch 0 (input n i j s)+age n i (pre s))%2^(order n i j+6)=
    (2^(order n i j)*7)%2^(order n i j+6)
  rw [e,Nat.pow_add,Nat.mul_mod_mul_left,Nat.mul_mod_mul_left,show 2^6=64 by decide,g]

theorem unaligned (h : valid n i s) (l : i≤n) (b : j<i) (d : Nat) (v : Word) :
    let c := active n i j s
    c.parse (c.row (age n i (pre s))) (3*d) v=false := by
  apply Bool.eq_false_iff.mpr
  intro a
  have e := (Spark.Source.unique (ghost n h l b) a).1
  unfold order at e;omega

end Rule30.ForwardLoom.Pivot
