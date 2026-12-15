import Rule30.WatchHeadCanalDiagonalWitness
import Rule30.CompassQueueFast

/-! Quantitative limits for a Tap at a Canal boundary.
The adjacent-tap statement is unconditional. Iterated bounds explicitly
take a coverage hypothesis for the auxiliary extension problem. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Frontier.Diagonal
open Ruler (frame)
open Flare.Coast
open Center.Reverse (word short)
open Watched.Control.Motion.Vault.Ray (hop)

open Fast (Clock)
variable {r p : Int} {x : Row} {A D H : Nat}

theorem clip (a : Track x r p A D) (t : Nat) (l : A≤t) (g : t+22≤D) :
    Track (frame x t) r (p-40*↑t) 0 22 := by
  intro k _ u
  have y := a (t+k) (by omega) (by omega)
  rw [Ruler.add] at y
  rw [show p-40*↑t+plate.drift*↑k=p+plate.drift*↑(t+k:Nat) by
    change p-40*↑t+ -40*↑k=p+ -40*↑(t+k:Nat)
    omega]
  exact y

theorem adjacent (a : Track x r p A D) (v : Rightmost (frame x H) x r) :
    D<A+H+22 := by
  apply Nat.lt_of_not_ge
  intro h
  apply separate (clip a A (Nat.le_refl _) (by omega)) (clip a (A+H) (by omega) (by omega))
  rw [Nat.add_comm,Ruler.add]
  exact Ruler.front v A

theorem tap (c : Clock) (j : Nat) (a : Track c.x (c.tap j) p A D) :
    D<A+c.P*2^j+22 := adjacent a (c.change j)


theorem atDistance {L R : Nat} (c : Cover plate L R)
    (a : Track x r p A D) (d : Nat) (v : Rightmost (frame x H) x (r+↑d)) :
    D<A+(L+R)*d+H+22 := by
  rw [Nat.add_mul]
  by_cases g : R*d≤D
  · have e := adjacent (a.translate c d g) v
    omega
  omega

theorem conditional (v : Cover plate 243 296) (c : Clock) (j d : Nat)
    (a : Track c.x r p A D) (g : c.tap j=r+↑d) :
    D<A+539*d+c.P*2^j+22 := by
  apply atDistance v a d
  rw [←g]
  exact c.change j

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Frontier.Diagonal
