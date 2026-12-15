import Rule30.CompassBellApertureSevenSoundParityLayers

/-! Shift the entire instrument east by a whole number of stations.
The clock still reads the same loaded table and the same real moves.
The stationary detector stays at its original sites. -/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Balance
open Rotor.Front.Pair.Compass.Queue

theorem translated (x : Row) (m t : Nat) :
    Ruler.frame (view x m) t=view (Ruler.frame x t) m := by
  funext i
  rw [Ruler.frame,Sound.live,view,view,Ruler.frame]
  congr 1
  omega

def relocate (c : Fast.Clock) (m : Nat) : Fast.Clock where
  x := view c.x m
  d := c.d+533*↑m
  P := c.P
  E := c.E
  B := c.B
  H := by
    intro i h
    rw [translated,view,view]
    exact c.H _ (by omega)
  L := by
    intro j
    rw [translated,view,view,show c.d+533*↑m-↑(c.B j)-533*↑m=c.d-↑(c.B j) by omega]
    exact c.L j

theorem kept {p : CTS.Program} {c : Fast.Clock} (h : c.Loaded p) (m : Nat) :
    (relocate c m).Loaded p := by
  apply Eq.trans _ h
  unfold Fast.Clock.table
  congr 1
  funext i
  change Ruler.frame (view c.x m) (c.P-1) (c.d+533*↑m+1+↑i.val)=_
  rw [translated,view,show c.d+533*↑m+1+↑i.val-533*↑m=c.d+1+↑i.val by omega]

theorem shiftedTap (c : Fast.Clock) (m k : Nat) :
    (relocate c m).tap k=c.tap k+533*↑m := by
  apply Rightmost.unique ((relocate c m).change k)
  change Rightmost (Ruler.frame (view c.x m) (c.P*2^k)) (view c.x m) _
  rw [translated]
  constructor
  · rw [view,view,Int.add_sub_cancel]
    exact (c.change k).1
  intro i l
  rw [view,view]
  exact (c.change k).2 _ (by omega)

def spread (q : Shell.Feed) (r : Int) (a : Flare.Focus.origin q.ref r) (m : Nat) : Shell.Strip where
  x := view q.physical m
  width := (q.strip r a).width +533*m
  left := Shell.start (Shell.across (x:=q.physical) (t:=q.t) (m:=0) ⟨q.waiting,rfl⟩ m)
  right := by
    intro i l
    exact (q.strip r a).right (i-533*↑m) (by omega)

theorem extent (q : Shell.Feed) (r : Int) (a : Flare.Focus.origin q.ref r) (m : Nat) :
    (spread q r a m).width=(r-(q.ref.tap q.k-(q.ray+533*↑m))).toNat := by
  have v : q.ref.tap q.k≤q.ref.d := by unfold Fast.Clock.tap;omega
  have w := a.1
  have u : 0≤q.ray := by
    unfold Shell.Feed.ray Shell.Feed.mouth Shell.Feed.endAt Shell.base Shell.distance Tower.Sentry.Canal.site
    omega
  change (r-q.shift).toNat+533*m=_
  unfold Shell.Feed.shift
  omega

end Rule30.Watched.Control.Seven.Edge.Sound.Balance
