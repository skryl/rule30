import Rule30.DoubleRelayReturnObserve

/-!
Every value of the quotient is consumed by ordinary DECY tests.
An odd half-count makes the final positive DECY take 256 ticks.
-/
namespace Rule30.Two.SignedRelay.Restore.Orbit.Joint.Machine.Return
open Drift (charge span)

variable {x : Row} {k m r y q p c : Nat}

def wait (p i : Nat) := span (min (2*i) p)

theorem Down.live (h : Down x p) (k i : Nat) (a : i≤charge p) (b : gap p≤m) :
    let z := run x (wait p i)
    sim.Rel (drain (charge p-i)) z ∧ inspect z k m=drain (charge p-i) := by
  have g := h.after (min (2*i) p) (by omega)
  rw [show charge p-i=charge (p-min (2*i) p) by unfold charge at *;omega]
  exact ⟨Accepted.drain g,g.read _ (by unfold gap at *;omega)⟩

theorem Ride.live (h : Ride x r q c) (k : Nat) (pos : q≠0) (b : lag r q c≤m) :
    sim.Rel (test r q c) x ∧ inspect x k m=test r q c :=
  ⟨Accepted.moving h pos,by rw [h.read k b,if_neg pos]⟩

theorem Ride.consume (h : Ride x r q c) (k : Nat) (b : lag r q c≤m) :
    let z := run x (span r+16)
    let p := q+r+2*c
    (∀ i≤charge p,
      sim.Rel (drain (charge p-i)) (run z (wait p i)) ∧
      inspect (run z (wait p i)) k m=drain (charge p-i)) ∧
    First z (gap p+9) := by
  have g := h.many r (by omega)
  rw [Nat.sub_self] at g
  dsimp only
  rw [run_add]
  exact ⟨fun i hi => g.release.live k i hi (by unfold gap lag at *;omega),g.release.report⟩

theorem live (k r y q : Nat) (a : r≤k) (ok : y+q≤r) :
    Ride (run (seed k r y) (512*y+span q)) (r-y-q) q 0 := by
  have g := (setup k r y a).many y (by omega) (by omega)
  rw [Nat.sub_self] at g
  rw [run_add]
  simpa using g.switch.many q (by omega)

theorem transfer (k r y q m : Nat) (a : r≤k) (ok : y+q≤r) (b : 64+512*r≤m) :
    let z := run (seed k r y) (512*y+span q)
    (q≠0 → sim.Rel (test (r-y-q) q 0) z ∧ inspect z k m=test (r-y-q) q 0) ∧
    (y+q<r → Drift.turn q=true →
      sim.Rel (bump (r-y-q-1) q 0) (run z 2) ∧ inspect (run z 2) k m=bump (r-y-q-1) q 0) := by
  have h := live k r y q a ok
  refine ⟨fun pos => h.live k pos (by unfold lag;omega),?_⟩
  intro g p
  rw [show r-y-q=r-y-q-1+1 by omega] at h
  exact ⟨Accepted.bump h p,h.bump k (by unfold lag;omega)⟩

theorem consume (k r y i m : Nat) (a : r≤k) (ok : y<r) (u : i≤charge (r-y)) (b : 64+512*r≤m) :
    let z := run (seed k r y) (512*y+span (r-y)+16+wait (r-y) i)
    sim.Rel (drain (charge (r-y)-i)) z ∧ inspect z k m=drain (charge (r-y)-i) := by
  have h := live k r y (r-y) a (by omega)
  rw [Nat.sub_self] at h
  have g := h.release
  rw [show r-y+2*0=r-y by omega] at g
  dsimp only
  rw [run_add,run_add _ (512*y+span (r-y))]
  exact g.live k i u (by unfold gap;omega)

end Rule30.Two.SignedRelay.Restore.Orbit.Joint.Machine.Return
