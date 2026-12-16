import Rule30.DoubleRelayBobbinTrackHeddleUniqueQueue
import Rule30.DoubleRelayBobbinTrackHeddleFeedSource

/-! The selected Feed rank is the only legal entrance at a fixed
plug length. For all authentic, post-launch retimings the length
required of a new plug grows at least exponentially with the rank. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Heddle.Unique
open Rotor.Front.Pair.Compass.Queue.Flare (Base bit same)
open HiddenTile.Fir (view view_run)
set_option Elab.async false
set_option maxHeartbeats 850000
set_option maxRecDepth 1900

open Rotor.Front.Pair.Compass.Queue
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
open Rotor.Front.Pair.Compass.Pulse (Word)
open Post

variable {p : CTS.Program} {w : Word} (i : Nat) (s : Feed.Plug)

theorem station (p : CTS.Program) (w : Word) :
    At (Feed.clock p w i s).x (Feed.date p w i) (Feed.shift p w i s) := by
  have e : view (run (Feed.clock p w i s).x (Feed.date p w i)) (Feed.shift p w i s)=
      run (Feed.row p w i s) (Feed.date p w i) := by
    funext j
    change run (Feed.origin p w i s) _ (Feed.shift p w i s+j)=_
    rw [Feed.physical,show Feed.shift p w i s+j-Feed.shift p w i s=j by omega]
  rw [At,e]
  exact Feed.ready _ _ _ _

/-- The command may be appointed at any time from its actual launch
onward. No divisibility by the strobe period is required. -/
theorem retime (p : CTS.Program) (w : Word) {k t : Nat} {u : Word}
    (v : u≠[]) (e : Reader.period p w*launch (3*k) u≤t) :
    3*↑(Reader.period p w*2^(3*k):Nat)-↑(Feed.date p w i)-8≤
      position (Feed.clock p w i s) (3*k+1) t-Feed.shift p w i s := by
  have z : available (Feed.clock p w i s) (3*k) u t := by
    change Reader.period p w*launch (3*k) u≤Reader.period p w*0+t
    simpa using e
  have g := command (station i s p w) z v
  change Feed.shift p w i s+3*↑(Reader.period p w*2^(3*k):Nat)-
    ↑(Reader.period p w*0:Nat)-↑(Feed.date p w i)-8≤_ at g
  rw [Nat.mul_zero] at g
  omega

theorem width (p : CTS.Program) (w : Word) {k t : Nat} {u : Word}
    (v : u≠[]) (e : Reader.period p w*launch (3*k) u≤t)
    (q : Feed.Plug) (b : At (Feed.clock p w i s).x t
      (position (Feed.clock p w i s) (3*k+1) t-Feed.port q)) :
    3*(Reader.period p w*2^(3*k))≤Feed.date p w i+q.1+10 := by
  have f := retime i s p w v e
  have g := site (station i s p w) b
  unfold Feed.port at g
  omega

variable (h : Reader.Live p w)
include h

theorem stage (k : Nat) :
    Reader.period p w*launch (3*k) (HiddenTile.Ivy.Fifo.line p w k)≤Feed.time p w i s k := by
  rw [Feed.time,Reader.date _ h]
  apply Nat.mul_le_mul_left (Reader.period p w)
  omega

theorem pin (k : Nat) :
    3*↑(Reader.period p w*2^(3*k):Nat)-↑(Feed.date p w i)-8≤Feed.pin p w i s k :=
  retime i s p w (h k) (stage i s h k)

theorem selected (k : Nat) :
    At (Feed.row p w i s) (Feed.time p w i s k) (Feed.pin p w i s k-Feed.port s) ↔ k=i := by
  have r := Feed.placed i s h
  have a : At (Feed.row p w i s) (Feed.date p w i) 0 := by
    have u : ∀x : Row,view x 0=x := by intro x;funext j;simp [view]
    rw [At,u]
    exact Feed.ready _ _ _ _
  constructor
  · intro b
    have d := site a b
    rcases Nat.lt_trichotomy k i with l|l|l
    · have := (Feed.ordered i s h l).2
      omega
    · exact l
    have := (Feed.ordered i s h l).2
    omega
  rintro rfl
  rwa [r.1,r.2,Int.sub_self]

theorem growing {k : Nat} (l : i<k) (q : Feed.Plug)
    (b : At (Feed.row p w i s) (Feed.time p w i s k) (Feed.pin p w i s k-Feed.port q)) :
    s.1<q.1 := by
  have g := site ((selected i s h i).2 rfl) b
  have d := (Feed.ordered i s h l).2
  have e := (Feed.placed i s h).2
  unfold Feed.port at *
  omega

end Rule30.DoubleRelay.Bobbin.Track.Heddle.Unique
