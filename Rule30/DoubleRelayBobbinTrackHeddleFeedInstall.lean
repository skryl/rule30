import Rule30.DoubleRelayBobbinTrackHeddleFeedStock

/-! Read command i at a chosen input of the stationary gate. Recover its strict western side from the required final state, leaving the entire source at and above the chosen moving tap intact. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Heddle.Feed
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
open Rotor.Front.Pair.Compass.Queue.Flare (Base bit inspect interior)
open HiddenTile.Ivy.Fifo (Word)
open HiddenTile.Fir (view view_run)
open ForwardLoom.Spur (heads)
open Post
set_option Elab.async false
set_option maxHeartbeats 2000000

open Quick.Seven.Library.Steer.Back (repair restore)
open Rotor.Front.Pair.Compass.Queue.Flare.Back (past)
variable (p : CTS.Program) (w : Word) (i : Nat)

def date := Reader.tick (original p w) p w i
def tap := (original p w).tap (3*i+1)
/-- A finite string of free cells from site two to the left of the arriving command.
The pair gives its length followed by its bits, low site first. -/
abbrev Plug := Nat × Nat
def direct : Plug := (0,0)
def port (s : Plug) : Int := 2+↑s.1
theorem high (s : Plug) : 2≤port s := by unfold port;omega

variable (s : Plug)
def shift := Reader.pin (original p w) p w i-port s
def source := view (original p w).x (shift p w i s)
def target : Row := install fun j =>
  if j<port s then s.2.testBit (j-2).toNat else run (source p w i s) (date p w i) j
def row := repair (source p w i s) (date p w i) (port s-1) (target p w i s)
def origin := view (row p w i s) (-shift p w i s)

theorem location : tap p w i+↑(date p w i)=shift p w i s+port s := by
  rw [shift,Int.sub_add_cancel];rfl

theorem mounted :
    run (row p w i s) (date p w i)=target p w i s ∧
    ∀t≤date p w i,∀j>port s-1-↑(date p w i)+↑t,
      run (row p w i s) t j=run (source p w i s) t j := by
  apply restore
  intro j l
  have := high s
  rw [target,install,if_neg (by omega),if_neg (by omega),if_neg (by omega)]

theorem ready : Ready (run (row p w i s) (date p w i)) := by
  rw [(mounted p w i s).1]
  exact armed _

theorem loaded (k : Nat) (g : k<s.1) :
    run (row p w i s) (date p w i) (2+↑k)=s.2.testBit k := by
  rw [(mounted p w i s).1,target,install,if_neg (by omega),if_neg (by omega),
    if_pos (by unfold port;omega),show (2+↑k-2:Int).toNat=k by omega]

theorem stock : Base (row p w i s) (-3-32*↑(date p w i)) (96-71*↑(date p w i)) :=
  past (ready p w i s).1

theorem physical (t : Nat) (j : Int) :
    run (origin p w i s) t j=run (row p w i s) t (j-shift p w i s) := by
  rw [origin,view_run,view,Int.add_comm,Int.sub_eq_add_neg]

theorem keeps (j : Int) (l : tap p w i≤j) : (original p w).x j=origin p w i s j := by
  have u := location p w i s
  have a : row p w i s (-shift p w i s+j)=source p w i s (-shift p w i s+j) :=
    (mounted p w i s).2 0 (by omega) _ (by omega)
  rw [origin,view,a,source,view,show shift p w i s+(-shift p w i s+j)=j by omega]

theorem above : tap p w i≤38 := by
  rw [tap,Clock.tap,show (original p w).d=38 from rfl]
  omega

theorem east (j : Int) (l : 38≤j) : origin p w i s j=Reader.east p w 38 j :=
  (keeps p w i s j (Int.le_trans (above p w i) l)).symm.trans (literal p w j l)

theorem blank (j : Int)
    (l : ↑(TrackOrigin.tag p w).length+1+(38:Int)<shift p w i s+j) :
    row p w i s j=false := by
  have e := east p w i s (shift p w i s+j) (by omega)
  rw [origin,view,show -shift p w i s+(shift p w i s+j)=j by omega] at e
  exact e.trans (Reader.blank p w 38 _ l)

def clock : Clock := clockOf p w (origin p w i s)
  (-3-32*↑(date p w i)+shift p w i s) (96-71*↑(date p w i)) (by
    intro j l
    rw [origin,view,stock p w i s _ (by omega)]
    congr 1;omega) (east p w i s)

end Rule30.DoubleRelay.Bobbin.Track.Heddle.Feed
