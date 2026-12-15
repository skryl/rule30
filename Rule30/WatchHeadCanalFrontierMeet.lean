import Rule30.WatchHeadCanalFrontierWake

/-!
Combine the two directions. A strip that is periodic according to
the forward calculation cannot contain the backward discrepancy if
it also contains the matching ray one spatial period to the east.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Frontier
open Ruler (frame)
open Watched.Control (Pair push)
open Fast (Clock)
open East (position)
open Compass.Pulse (Word)

variable {x : Row} {b i : Int} {s t D : Nat} {c : Clock} {e : Encoding} {w : Word}

theorem overlap (h : Lower x b 0) (g : Wake x b t s D)
    (l : cut s+533≤D) (f : t+41*((t+1)/129+1)+533≤D) : False := by
  let n := (t+1)/129
  have a := cold (n:=n) (k:=t) h (by unfold n;omega)
  have q := g.same (D-533) (by omega) (by omega)
  apply g.different
  have y : ref s D=ref s (D-533) := by
    rw [ref,ref,ground,ground,field,field,show 493*s+D=493*s+(D-533)+533 by omega,periodic]
  rw [y,←q,read,read,frame,frame,
    show b-↑D+↑t=b-↑(D-533:Nat)+↑t-533 by omega,
    repeats a (i:=b-↑(D-533:Nat)+↑t) (by unfold n;omega)]

theorem middle (h : Lower x b 0) (q : Rightmost (frame x t) x i) :
    21853*(b+1) ≤ 21853*(i+577)+24990*↑t := by
  apply Int.le_of_not_gt
  intro r
  let s := 2890*t/21853
  let v := t-s
  let D := (b-i).toNat
  have g : Rightmost (frame x (v+s)) x (b-↑D) := by
    rw [show v+s=t by unfold v s;omega,show b-↑D=i by unfold D;omega]
    exact q
  have u := budget s
  have z : cut s+533≤D := by unfold D s at *;omega
  exact overlap h (backwards s g h (by omega)) z (by unfold D v s;omega)

theorem bound (h : e.left=wall) (q : c.x=e.row w) (j u : Nat) :
    21853*(e.start w+↑(c.P*u:Nat)) ≤
      21853*(position c j u+577)+49980*↑(c.P*2^j:Nat) := by
  have g := c.change (j+1)
  change Rightmost (frame c.x (c.P*2^(j+1))) c.x _ at g
  rw [q] at g
  have v := middle (region h w) g
  rw [Nat.pow_succ,←Nat.mul_assoc] at v
  unfold position
  omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Frontier
