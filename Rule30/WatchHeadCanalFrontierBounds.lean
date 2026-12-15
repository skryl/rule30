import Rule30.WatchHeadCanalFrontierSearch

/-! Explicit return thresholds measured against physical elapsed time.
The threshold allows all tapes that start with a marked one. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Frontier
open East
open Fast (Clock)
open Compass.Pulse (Word)

variable {e : Encoding} {c : Clock} {w v : Word} {k u m d a b : Nat} {r : Int}
  {p : Plan.Target}

theorem singleton : Allowed a b 0 ↔ 21853*a<14713*b := by
  unfold Allowed Speed.low Speed.floor
  omega

theorem second : Allowed a b 1 ↔ 284089*a<267429*b := by
  simp only [Allowed,Speed.low,Speed.floor]
  omega

theorem endpoint (m : Nat) :
    ¬Allowed (21853*Speed.low m-49980) (21853*Speed.low m) m := by
  have z : 49980≤21853*Speed.low m := by unfold Speed.low;omega
  rw [Allowed,show 21853*Speed.low m-(21853*Speed.low m-49980)=49980 by omega]
  omega

theorem allMarked (h : e.left=wall) (g : 21853*a<14713*b)
    (s : Halts CTS.next p.marked (CTS.initial p.prog w) → Speed.Reaches e w r d a b 0 p) :
    Halts CTS.next p.marked (CTS.initial p.prog w) ↔ decideBy e w r d a b p=true :=
  reduction h (singleton.mpr g) s

theorem late (h : e.left=wall) (q : c.x=e.row w) (f : c.E=launch 0 w)
    (g : Age.Run p.prog c 0 k u) (s : c.Mark p.prog.size p.mark.val (c.row u))
    (l : m<(Age.current p.prog w k).length) (a1 : Allowed a b m)
    (v : stop e w r d a b<k) :
    ¬Responds (run c.x (c.P*u)) (position c (3*k) u) r (d+a*(c.P*u)/b) := by
  intro t
  have lim := limit (p:=p) h q f g s l a1 (d:=d) (r:=r) (by have := t.reach;omega)
  have p1 := Nat.two_pow_pos (3*k)
  have := (Nat.le_log2 (by omega : size e w r d a b≠0)).mpr lim
  unfold stop at v;omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Frontier
