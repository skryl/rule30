import Rule30.MovingLinkSharp
import Rule30.WatchHeadCanalBetweenWest
import Rule30.WatchHeadCanalRepetitionTransmission

/-! A locked station prevents two synchronized Canal clocks to
its east from lasting as long as their western triangle needs
to cross the locked interval. In particular the next station
cannot even supply its own clock for 78 consecutive ticks. -/
namespace Rule30.MovingLink
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Frontier.Diagonal (fieldAt)

variable {x : Row} {d e : Int} {p t T : Nat}

theorem fragment (h : Locked x d t) (v : d+9≤e)
    (w : ∀ i : Nat, i≤(e-d+3).toNat → x (e-↑i)=ground p i) : False := by
  apply thirteen h
  refine ⟨d-3-e-41*↑p,?_⟩
  intro i hi
  let j := (e-(d-3+↑i)).toNat
  rw [show d-3+↑i=e-↑j by omega,w j (by omega),←fieldAt]
  congr 1
  omega

theorem noExtension (h : Locked x d t) (v : d+9≤e) (p : Nat) :
    ¬Lower x e p := fun w => fragment (p:=p) h v (fun i _ => w i)

theorem displaced (h : Locked x d t) (v : d+9≤e) (p : Nat) (hi : 77≤T)
    (k : e≤d+14+↑T) : ¬Between.Clocks x e p T := by
  intro g
  have y := preserved (y:=run x) h (driven x d) 24
  apply fragment (e:=e) (p:=24+p) y v
  exact fun i _ => g.triangle hi (by omega) (by omega) (by omega)

theorem nextClock (h : Locked x d t) (n : Nat) :
    ∃ q ≤ 77, run x (n+q) (d+41) ≠ clock (q+(t+n+12)) := by
  apply Classical.byContradiction
  intro a
  have l := preserved (y:=run x) h (driven x d) n
  apply displaced (e:=d+41) l (by omega) (t+n+12) (T:=77) (by decide) (by omega)
  intro q k
  constructor
  · rw [←run_add]
    exact Classical.byContradiction fun e => a ⟨q,k,e⟩
  have u := (preserved (y:=run (run x n)) l (driven _ d) q).1
  rw [show d+41-41=d by omega]
  exact (u.phase (u:=q+(t+n+12)+1) (by omega)).current

open Repetition

theorem noReuse {y : Nat → Row} {a b c : Bool} (f : Follows y d) (u : Start y d a b c)
    (v : Within false a b c) (n : Nat) (w : d+9≤e) (p : Nat) :
    ¬Lower (y (217+n)) e p := noExtension (f.sealed u v n) w p

end Rule30.MovingLink
