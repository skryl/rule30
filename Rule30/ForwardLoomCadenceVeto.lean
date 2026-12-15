import Rule30.ForwardLoomCadenceLanguage

/-! At the positive event a one-cell veto destroys every empty
parse. On negative inputs the unrelated singleton parse remains
unaligned, even after all the prefix writes. -/
namespace Rule30.ForwardLoom.Cadence
open Rotor.Front.Pair.Compass.Queue.Flare.Copy renaming flip → invert
open Rotor.Front.Pair.Compass.Queue.Fast (Clock precision)
open Rotor.Front.Pair.Compass.Queue (launch)
open Rotor.Front.Pair.Compass.Pulse (Word)
open Spark (tap)

variable (n : Nat) {s : Flags} {j : Nat}
def edit (s : Flags) := invert (release n (n+1) s) (pin n (pad s))
def altered (s : Flags) : Row := fun i => edit n s (i+↑(ticks n (pad s)))

theorem one (s : Flags) (i : Int) :
    edit n s i≠release n (n+1) s i ↔ i=pin n (pad s) := by
  rw [edit,invert];split <;> simp_all

theorem rightmost (h : valid n s) :
    let c := active n (n+1) s
    Rightmost (altered n s) (c.row (age n (pad s))) (tap c (index n)) := by
  let c := active n (n+1) s
  have g (i : Int) : c.row (age n (pad s)) i=
      release n (n+1) s (i+↑(ticks n (pad s))) := by
    rw [Clock.row,Ruler.frame,show c.P=period n from pace n (pad s) (tail n (n+1))]
    rw [release,encoded n h (Nat.le_refl _),wrapped];rfl
  have p : tap c (index n)+↑(ticks n (pad s))=pin n (pad s) :=
    position n _ _ (width h)
  refine ⟨?_,?_⟩
  · rw [altered,g,p];exact (one n s _).mpr rfl
  intro i l
  rw [altered,g]
  apply Classical.byContradiction
  intro u
  have a := (one n s _).mp u
  change tap c (index n)<i at l
  omega

theorem contactAge (h : valid n s) :
    (active n (n+1) s).E+age n (pad s)=launch (3*index n) [] := by
  rw [initialAge n h];exact legal n h

theorem erased (h : valid n s) (k : Nat) : (active n (n+1) s).parse (altered n s) k []=false := by
  let c := active n (n+1) s
  have m := rightmost n h
  apply Bool.eq_false_iff.mpr
  intro a
  have u := Glass.address (contactAge n h) a (fun r l =>
    m.2 _ (Int.lt_trans (c.decrease (3*index n+1)) l))
  subst k
  have g := light n (pad s) (tail n (n+1)) (Nat.le_refl _)
  exact m.1 ((g _ _ a).trans (g.fired (contactAge n h)).symm)

theorem ghost (h : valid n s) (l : j<n+1) :
    let c := active n j s
    c.parse (c.row (age n (pad s))) (order n j) [true]=true := by
  have a := Spark.Source.ghost n j l
  dsimp only at a ⊢
  rw [Clock.parse,Clock.test] at a ⊢
  change (initial n (tail n j)+delay (pad s)+age n (pad s))%_=_
  rw [Nat.add_assoc,finish n (width h),divisible n (Nat.le_of_lt l)]
  have p : precision (order n j) [true]=3*span n+precision (Spark.Source.order n j) [true] := by
    rw [precision,precision,order,Nat.add_assoc]
  have q : launch (order n j) [true]=radix n*launch (Spark.Source.order n j) [true] := by
    rw [Rotor.Front.Pair.Compass.Queue.formula,Rotor.Front.Pair.Compass.Queue.formula,
      order,radix,Nat.pow_add,Nat.mul_assoc]
  rw [p,Nat.pow_add,q,radix,Nat.mul_mod_mul_left,Nat.mul_mod_mul_left]
  exact congrArg (2^(3*span n) * ·) a

theorem unaligned (h : valid n s) (l : j<n+1) (i : Nat) (v : Word) :
    let c := active n j s
    c.parse (c.row (age n (pad s))) (3*i) v=false := by
  apply Bool.eq_false_iff.mpr
  intro a
  have d := (Spark.Source.unique (ghost n h l) a).1
  unfold order Spark.Source.order at d;omega

end Rule30.ForwardLoom.Cadence
