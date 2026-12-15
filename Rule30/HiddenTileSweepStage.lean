import Rule30.HiddenTileSweepClock

/-! A reusable comparison. Recovery is unconditional. In a
reporting stage the first full alarm is at the usual arrival time.
In a passing stage the full alarm is absent at every tick. -/
namespace Rule30.HiddenTile.Sweep
open Curtain (top Track model Quiet detector port time clockPair Linked copy pieces size)
open Restart (Matches Bits under edge gap)
open Ruler (frame)

def plant (k : Nat) (w : Bits) (m : Nat) (y : Row) : Row := fun i =>
  if i<port k w.length then
    under clockPair 0 (time k w.length) (coat m (loss k) y) i
  else copy (size w.length) (pieces k w) i

def Ready (x : Row) (k : Nat) (w : Bits) (m : Nat) (y : Row) :=
  Matches x (plant k w m y) (size w.length)

def delay (k n m : Nat) := time k n+9*loss k+gap m

variable {x y : Row} {k m t : Nat} {w : Bits}

theorem quiet (k : Nat) (w : Bits) (m : Nat) (y : Row) :
    Quiet (plant k w m y) (size w.length) := by
  intro x a b hit
  apply Curtain.quiet k w m y (model (size w.length) (Curtain.plant k w m y))
    (Curtain.modeled _ _) (Curtain.reached _ _)
  apply Curtain.transfer a (Curtain.modeled _ _) _ hit
  intro i lo hi
  rw [b i hi,Curtain.reached _ _ i hi,plant,Curtain.plant,
    if_neg (by unfold port time Curtain.budget;omega),
    if_neg (by unfold port time Curtain.budget;omega)]

theorem Ready.high (a : Ready x k w m y) : Linked x k w := by
  let p := copy (size w.length) (pieces k w)
  let z := fun i => if i<port k w.length then p i else x i
  refine ⟨z,(Curtain.printed _ _).congr ?_,?_⟩
  · intro i hi
    dsimp only [z]
    split
    · rfl
    rename_i h
    rw [a i hi,plant,if_neg h]
  intro i hi
  dsimp only [z]
  rw [if_neg (by omega)]

theorem Ready.lower (a : Ready x k w m y) :
    ∀ i : Int, i<(0:Int)-↑(time k w.length) →
      x i=under clockPair 0 (time k w.length) (coat m (loss k) y) i := by
  intro i hi
  rw [a i (by unfold size;omega),plant,if_pos (by unfold port;omega)]

theorem Ready.safe (a : Ready x k w m y) (d : Nat)
    (l : loss (k-w.count true)≤d) (r : d≤time k w.length) :
    ∀ i : Int, i< -2*(↑d:Int) →
      run x (time k w.length) i=coat m (loss k) y i := by
  let u := time k w.length-d
  have z : u+d=time k w.length := by unfold u;omega
  have e := a.lower
  rw [←z] at e
  have f := recover e (fun t ht => by
    rw [z,Int.zero_sub]
    exact common a.high (by unfold u at ht;omega))
  intro i hi
  rw [←z]
  exact f _ (by omega)

theorem Ready.reach (a : Ready x k w m y) :
    Reach x (time k w.length) m (loss k) y :=
  a.safe _ (by unfold loss;omega) (by unfold time loss;omega)

theorem Ready.restart (a : Ready x k w m y) :
    Matches (run x (delay k w.length m)) y m := a.reach.restart

theorem Ready.good (a : Ready x k w m y) (h : k≤w.count true) :
    Restart.Bar x (time k w.length) (Sweep.lower m (loss k)) (-2) := by
  have z := a.safe 0 (by unfold loss;omega) (by omega)
  intro i l r
  rw [z _ (by omega),coat,if_neg (by omega)]
  rfl

theorem Ready.hold (a : Ready x k w m y) (h : k≤w.count true) (q : Quiet y m)
    (ht : t<delay k w.length m) : ¬detector.fires (run x t) := by
  by_cases e : t<time k w.length
  · exact a.high.before h e
  by_cases u : t<time k w.length+9*loss k
  · have f := (a.good h).move (by decide) (t-time k w.length) (-5)
      (by have := (Restart.margins m).2;unfold Sweep.lower;omega) (by decide)
    rw [Nat.add_sub_of_le (by omega : time k w.length≤t)] at f
    intro bad
    have r := Curtain.narrow bad 7 (by decide)
    rw [frame,show (-12:Int)-↑t+↑(7:Nat)+↑t= -5 by omega,f] at r
    exact Bool.false_ne_true r
  let n := t-(time k w.length+9*loss k)
  rw [show t=time k w.length+9*loss k+n by unfold n;omega]
  exact a.reach.quiet q (by unfold n;unfold delay at ht;omega)

end Rule30.HiddenTile.Sweep
