import Rule30.CopperGuardThreadGate

/-!
A launch-cell flip complements the selected moving tap through
any lag to contact. The deadline and its offset are separate
from the definition of the autonomous Rule 30 movie.
-/
namespace Rule30.Copper.GuardThread.Rail
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Queue.Binary (age body)
open Queue.Fast (Clock)
open Queue.Tower.Sentry
open Ruler (frame)
open GuardFork (Socket)

variable (r : Rail) (w : Word) (d : Nat)
variable (e : r.tick w r.K+d=r.socket.tick)
include e

theorem contact : r.sample w r.K d=r.bit w := by
  rw [sample,e,emitter]
  have p : r.clock.tap (r.K+1)-r.station+↑r.socket.tick=r.origin := r.position
  rw [p]
  exact r.capture _

theorem retained :
    let t := r.tick w r.K
    let x := run (r.row w) t
    let u := r.emitter r.K t
    Rightmost (run (Copper.flip x u) d) (r.scene w) r.origin := by
  let t := r.tick w r.K
  let x := run (r.row w) t
  let u := r.emitter r.K t
  have f : Rightmost (Copper.flip x u) x u := by
    refine ⟨by simp [Copper.flip],?_⟩
    intro i h
    rw [Copper.flip,if_neg (by omega)]
  have g := f.after d
  have p : u+↑d=r.origin := by
    have h : r.clock.tap (r.K+1)-r.station+↑r.socket.tick=r.origin := r.position
    rw [←e] at h
    unfold u t emitter;omega
  have a : run x d=r.scene w := by unfold x t;rw [←run_add,e];rfl
  rw [p,a] at g
  exact g

end Rule30.Copper.GuardThread.Rail
