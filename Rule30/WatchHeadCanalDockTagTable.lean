import Rule30.WatchHeadCanalDockTag

/-! The 23-site words occur exactly on the selected moving taps
between the opening tick and the final command, inclusive. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Dock.Tag
open Watched.Control.Motion.Vault (Ray.walk)
set_option maxRecDepth 50000
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 150000

def Good (s : Deck) := scan s.gap (s.gap+1) 0 s.start=true

theorem two : Good Two.deck := by unfold Good;decide +kernel

private theorem a : scan 28080 8192 19889 Three.Trace.start=true := by decide +kernel
private theorem b : scan 28080 8192 11697 Three.Trace.at8192=true := by decide +kernel
private theorem c : scan 28080 8192 3505 Three.Trace.at16384=true := by decide +kernel
private theorem d : scan 28080 3505 0 Three.Trace.at24576=true := by decide +kernel

private theorem merge {g k r z q : Nat} (m : Nat) (a : scan g k r z=true) (h : Ray.walk z k=q)
    (e : m=k+r) (b : scan g r 0 q=true) : scan g m 0 z=true := by
  subst m
  exact join a h b

theorem three : Good Three.deck :=
  merge 28081 a Three.Trace.r0 (by decide) (merge 19889 b Three.Trace.r8192 (by decide)
    (merge 11697 c Three.Trace.r16384 (by decide) d))

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Dock.Tag
