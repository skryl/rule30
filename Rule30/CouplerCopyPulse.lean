import Rule30.CouplerCopyChain
import Rule30.CopperUnique

/-! Every complete Canal pulse on an orbit that admits a low-bit
sender panel comes from that one contact. This includes all sites
east and west, and the entire history preceding the panel. -/
namespace Rule30.Coupler.Copy
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
variable {x : Row} {d e : Int} {u t : Nat}

theorem complete (g : Panel (run x u) d) :
    Pulse (run x t) e ↔ run x u (d+31)=false ∧
      ∃ m : Nat,t=u+(72+129*m) ∧ e=d-41*↑m := by
  cases a : run x u (d+31) with
  | true => exact iff_of_false (quietHalf g.1 (g.block a).1) (fun h => Bool.false_ne_true h.1.symm)
  | false =>
    have r := (g.fire a).2
    rw [←run_add] at r
    rw [and_iff_right rfl]
    simp only [←Nat.add_assoc]
    apply fresh r (by decide)
    intro y h z
    have m := Copper.mismatch h
    rw [show d+41-41=d by omega] at m
    change run y 57=run x u at z
    rw [z] at m
    exact m g

end Rule30.Coupler.Copy
