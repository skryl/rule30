import Rule30.ForwardLoomGridCrossing

/-! The physical row separates all operand pairs at one length,
even when both trajectories preserve the oscillator forever. The
unique gate identifies the outer field. The retained age identifies
the middle field. -/
namespace Rule30.ForwardLoom.Grid
open Rotor.Front.Pair.Compass.Queue.Flare.Key (unique)
open Ruler (frame)
open Spark (Mount)

private theorem retained (q : Mount) (s d : Nat) (e : q.t=q.ref.P*d) (z : Int)
    (b : q.ref.tap (Spark.rank q.command)≤z) :
    frame (q.physical s) q.t (z-q.shift)=q.ref.row (s+d) z := by
  rw [q.trace _ _ _ (by unfold Mount.shift;omega),Int.sub_add_cancel,
    Rotor.Front.Pair.Compass.Queue.Fast.Clock.add,←e]

variable (n : Nat) {i j k r : Nat}

theorem view (h : i≤n) (l : j≤n) (z : Int) (b : (panel n).tap (rank n i)≤z) :
    frame (code.row (input n i j)) (ticks n i) (z-(mount n i).shift)=
      (panel n).row (baseRate n*date n i j) z := by
  have e : (mount n i).t=(mount n i).ref.P*(baseRate n*duration n i) := by
    change ticks n i=(panel n).P*_
    rw [dyadic,ticks,Nat.mul_assoc]
  have g := retained (mount n i) (rate n j*start n i j) _ e z b
  rw [multiplier n l,Nat.mul_assoc,←Nat.mul_add] at g
  rw [installed n h l,board,multiplier n l,Nat.mul_assoc]
  exact g

theorem unequalOrder (h : i≤n) (l : k≤n) (s : j<k) (a : j≠i) (b : k≠i) :
    order n i j≠order n i k := by
  have := gaps n h j;have := gaps n h k;have := gaps n l k
  have := gaps n (show j≤n by omega) j
  have := pos j;have := pos i;have := jump s
  unfold order
  rcases Nat.lt_or_gt_of_ne a with u|u
  · have := jump u
    rcases Nat.lt_or_gt_of_ne b with v|v
    · have := jump v;omega
    have := jump v;omega
  have := jump u;omega

theorem sameOrder (h : i≤n) (l : j≤n) (p : k≤n) (a : j≠i) (b : k≠i)
    (e : code.row (input n i j)=code.row (input n i k)) : order n i j=order n i k := by
  have g : baseRate n*date n i j%2^(rank n i)=baseRate n*date n i k%2^(rank n i) := by
    rw [←(panel n).residue,(panel n).band]
    intro z u _
    rw [←view n h l z (Int.le_of_lt u),←view n h p z (Int.le_of_lt u),e]
  have m : Order (order n i j) (date n i j) := physical n h l a
  have t : Order (order n i k) (date n i k) := physical n h p b
  have y : baseRate n%2=1 := Lens.odd _
  have w : order n i j<rank n i := by
    have := small n h l;unfold rank Spark.rank;omega
  exact ((m.mul y).lower w g).unique (t.mul y)

theorem faithful (h : i≤n) (l : j≤n) (p : r≤n) (q : k≤n)
    (e : code.row (input n i j)=code.row (input n r k)) : i=r ∧ j=k := by
  have a := opening n h l
  have b := opening n p q
  have d := a.starts
  rw [e] at a d
  have v := (unique d a b).1
  have u : i=r := by
    rcases Nat.lt_trichotomy i r with t|t|t
    · have := ordered n p t;omega
    · exact t
    have := ordered n h t;omega
  subst r
  refine ⟨rfl,?_⟩
  have f := ringsAt n h l
  rw [e,ringsAt n h q] at f
  by_cases z : j=i
  · exact z.trans (f.mpr z).symm
  have y : k≠i := fun g => z (f.mp g)
  have w := sameOrder n h l q z y e
  rcases Nat.lt_trichotomy j k with t|t|t
  · exact False.elim (unequalOrder n h q t z y w)
  · exact t
  exact False.elim (unequalOrder n h l t y z w.symm)

end Rule30.ForwardLoom.Grid
