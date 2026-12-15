import Rule30.CompassGrowthCounterRaceCancelPort

/-!
A constant X discrepancy and the usual Y wave. The lower half
knows only X. Its target changes one site on a periodic wall.
The upper half knows only Y and has an unrestricted suffix above
the five cells needed to launch the wave.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel
open Queue.Flare (bit)
open Quick.Seven.Library.Steer.Back (repair restore)

def base (i : Nat) := 286*(i+1)
def meet (i : Nat) := base i+3
def right (x : Nat) : Int := 6-↑(meet x)
def target := Growth.replace ref 6 true
def lower (x : Nat) := repair ether (meet x) 6 target
def seed (x y : Nat) : Row := fun j => if j<0 then lower x j else upper (y+1) j
def observed (x y i : Nat) := run (seed x y) (meet i)

theorem medium (x : Nat) (j : Int) : run ether (meet x) j=ref j := by
  rw [periodic,ref]
  apply Queue.Flare.same
  unfold meet base
  omega

theorem under (x : Nat) :
    run (lower x) (meet x)=target ∧
      ∀ t≤meet x,∀ j>right x+↑t,run (lower x) t j=run ether t j := by
  apply restore
  intro j l
  rw [medium,target,Growth.replace,if_neg (by omega)]

theorem ahead (x y t : Nat) {j : Int} (p : right x+↑t<j) :
    run (seed x y) t j=run (upper (y+1)) t j := by
  apply light_cone
  intro k l _
  rw [seed]
  split
  · rename_i h
    have q := (under x).2 0 (Nat.zero_le _) k (by omega)
    rw [run,run] at q
    rw [q,upper,if_pos (by unfold head;omega)]
  rfl

variable {x y i t : Nat}

theorem beneath (a : t≤meet x) (b : t≤meet y) {j : Int} (u : j≤11) :
    run (seed x y) t j=run (lower x) t j := by
  induction t generalizing j with
  | zero =>
    rw [run,run,seed]
    split
    · rfl
    rename_i h
    have p := (under x).2 0 (Nat.zero_le _) j (by unfold right meet base;omega)
    rw [run,run] at p
    rw [p,upper,if_pos (by unfold head;omega)]
  | succ t ih =>
    by_cases g : right x+↑(t+1:Nat)<j
    · rw [ahead _ _ _ g,(under _).2 _ a _ g,before _ _ (by
        unfold head;unfold meet base at b;omega)]
    have v : j≤6 := by unfold right at g;omega
    rw [run,run,step,step,ih (by omega) (by omega) (by omega),
      ih (by omega) (by omega) (by omega),ih (by omega) (by omega) (by omega)]

theorem bottom (l : x≤y) {j : Int} (h : j≤11) : observed x y x j=target j := by
  rw [observed,beneath (Nat.le_refl _) (by unfold meet base;omega) h,(under x).1]

theorem top (a : i≤x) {j : Int} (h : 7≤j) :
    observed x y i j=run (upper (y+1)) (meet i) j :=
  ahead _ _ _ (by unfold right meet base;omega)

theorem floor (a : i≤x) (b : i≤y) {j : Int} (l : -36≤j) (h : j≤11) :
    observed x y i j=if j=6 then decide (i=x) else ref j := by
  by_cases q : i=x
  · subst i
    rw [bottom b h,target,Growth.replace,decide_eq_true rfl]
  rw [observed,ahead _ _ _ (by unfold right meet base;omega),
    before _ _ (by unfold head meet base;omega),medium]
  split
  · rename_i e;rw [e,decide_eq_false q];decide
  rfl

theorem untouched (a : i≤x) (b : i<y) : pins (observed x y i) (decide (i=x)) false := by
  intro j l u
  by_cases h : j≤11
  · rw [floor a (Nat.le_of_lt b) l h,port,if_neg (show j≠13 by omega)]
  rw [top a (by omega),before _ _ (by unfold head meet base;omega),medium,port,if_neg (by omega)]
  split
  · rename_i e;rw [e];decide
  rfl

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel
