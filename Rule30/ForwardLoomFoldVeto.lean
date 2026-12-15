import Rule30.ForwardLoomFoldHistory

/-! Veto a positive by removing its single empty cell.
All low gates carry an actual unaligned singleton parse. -/
namespace Rule30.ForwardLoom.Fold
open Rotor.Front.Pair.Compass.Queue.Flare.Copy renaming flip → invert
open Rotor.Front.Pair.Compass.Queue.Fast (Clock precision)
open Rotor.Front.Pair.Compass.Queue (launch)
open Rotor.Front.Pair.Compass.Pulse (Word)
open Spark (tap)
open Cadence (Flags)

variable (n : Nat) {s : Flags} {b c : Nat} {w : Word}
def edit (w : Word) := invert (release n w) (pin n w)
def altered (w : Word) : Row := fun r => edit n w (r+↑(ticks n w))

theorem single (w : Word) (r : Int) :
    edit n w r≠release n w r ↔ r=pin n w := by
  rw [edit,invert];split <;> simp_all

theorem rightmost (u : 0<n) (h : w.length=size n) :
    let z := clock n w
    Rightmost (altered n w) (z.row (age n w)) (tap z (index n)) := by
  let z := clock n w
  have g (r : Int) : z.row (age n w) r=release n w (r+↑(ticks n w)) := by
    rw [Clock.row,Ruler.frame,show z.P=period n from pace n w,release,installed n u h,wrapped]
    rfl
  have p : tap z (index n)+↑(ticks n w)=pin n w := position n w h u
  refine ⟨?_,?_⟩
  · rw [altered,g,p];exact (single n w _).mpr rfl
  intro r d
  rw [altered,g]
  apply Classical.byContradiction
  intro t
  have a := (single n w _).mp t
  change tap z (index n)<r at d
  omega

theorem erased (h : Valid n b s) (a : good n b c) (k : Nat) :
    let v := input n b c s
    (clock n v).parse (altered n v) k []=false := by
  let v := input n b c s
  let z := clock n v
  have s := lengthIn n h (Nat.le_of_dvd (h.positive n) a.2.2)
  have m := rightmost n (h.positive n) s
  have e : z.E+age n v=launch (3*index n) [] := legalDate n h a
  apply Bool.eq_false_iff.mpr
  intro d
  have u := Glass.address e d (fun r f =>
    m.2 _ (Int.lt_trans (z.decrease (3*index n+1)) f))
  subst k
  have g := light n v s (h.positive n) (Nat.le_refl _)
  exact m.1 ((g _ _ d).trans (g.fired e).symm)

theorem logical (h : Valid n b s) (a : c<b) :
    let v := input n b c s
    launch 0 v+age n v=shift n (b-c)+budget n := by
  dsimp only
  have f := finish n (h.positive n) (lengthIn n h (by have := h.le;omega : c≤n))
  rw [rawDiff n h a];omega

theorem ghost (h : Valid n b s) (a : c<b) :
    let v := input n b c s
    let z := clock n v
    z.parse (z.row (age n v)) (order n (b-c)) [true]=true := by
  obtain ⟨r,e,g⟩ := windows n (by omega : 0<b-c) (by have := h.le;omega)
  dsimp only
  rw [Clock.parse,Clock.test,Rotor.Front.Pair.Compass.Queue.formula (order n (b-c)) [true],precision]
  change (launch 0 (input n b c s)+age n (input n b c s))%2^(order n (b-c)+6)=
    (2^(order n (b-c))*7)%2^(order n (b-c)+6)
  rw [logical n h a,e,Nat.pow_add,Nat.mul_mod_mul_left,Nat.mul_mod_mul_left,
    show 2^6=64 by decide,g]

theorem unaligned (h : Valid n b s) (a : c<b) (d : Nat) (v : Word) :
    let w := input n b c s
    let z := clock n w
    z.parse (z.row (age n w)) (3*d) v=false := by
  apply Bool.eq_false_iff.mpr
  intro l
  have e := (Spark.Source.unique (ghost n h a) l).1
  unfold order at e;omega

end Rule30.ForwardLoom.Fold
