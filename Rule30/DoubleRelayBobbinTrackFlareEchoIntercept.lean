import Rule30.DoubleRelayBobbinTrackFlareEchoRecord
import Rule30.DoubleRelayBobbinTrackFlareEchoReel
import Rule30.FlareInterceptSimulation

/-! The Intercept family reaches an unbounded sequence of live
generated heads. Editing any one of them on its own command row
prevents every report. The original flight gives reports forever. -/
namespace Rule30.DoubleRelay.Bobbin.Track.FlareEcho
open Rotor.Front.Pair.Compass.Queue.Flare
open Intercept (seed slot tickAt turn path)
set_option Elab.async false

private theorem enabled (m : Nat) (v : Bool) : Armed (seed m v) (site 0) := by
  apply armed
  intro i l
  rw [seed,Intercept.board,if_neg (by unfold Mill.point Mill.base;omega)]

theorem fired (m : Nat) : first (seed m true) (tickAt (slot m)+40) := by
  have h := (Intercept.armed (slot m)).alarm
  rw [show tickAt (slot m)+40=Mill.event (slot m)+1 by unfold tickAt Mill.event;omega]
  exact h

theorem intercept (m : Nat) (v : Bool) :
    Verdict (run (seed m v)) v (tickAt (slot m)+40) := by
  constructor
  · intro e;subst v
    exact record (enabled m true) (fired m)
  intro e t
  subst v
  apply matched (p:=38+39*↑t) _ (by omega)
  intro i _ _
  rw [seed,Intercept.clear,Mill.Socket.orbit]
  congr 1;omega

theorem language {m : Nat} (l : 0<m) (v : Bool) :
    recurring (Intercept.code.row (Intercept.input m v)) ↔
      Halts CTS.next CTS.halted (Intercept.beginAt (Intercept.input m v)) := by
  rw [Intercept.encoded v l,Intercept.language l]
  exact (intercept m v).exact.2

/-- A diagnostic at the moving probe itself. At j=turn m this
changes the head of the first wholly generated tape. -/
def veto (m j t : Nat) :=
  let x := seed m true
  if t<tickAt j then run x t
  else run (Copy.flip (run x (tickAt j)) (path x j)) (t-tickAt j)

/-- Includes the full history before, at and after a single change
on any generated command or the exhaustion appointment itself. -/
theorem suppressed (m j : Nat) (l : turn m≤j) (u : j≤slot m) (t : Nat) :
    clear (veto m j t) := by
  dsimp only [veto]
  split
  · next b =>
    exact before (enabled m true) (fired m) (by unfold tickAt at *;omega)
  rw [Intercept.back m j l u]
  apply matched (p:=38+39*↑t) _ (by omega)
  intro i _ g
  change run (Intercept.interceptEdit (seed m true) (slot m) j) _ i=_
  rw [seed,Intercept.restore (Intercept.armed (slot m)) (by unfold turn at l;omega) u _
    (by unfold Mill.delta;omega),Nat.add_sub_of_le (by omega)]
  congr 1;omega

end Rule30.DoubleRelay.Bobbin.Track.FlareEcho
