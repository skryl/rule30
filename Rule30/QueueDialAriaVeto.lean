import Rule30.QueueDialAriaWest

/-! The one-step receipt is a veto strictly west of the ray. Editing the receipt preserves every later value on the ray and its entire east half-line. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Aria
open Pulse (Word)
open Fast (Clock raw shape)
open Ruler (frame)
open Flare (Base)
open Flare.Focus.Path (live)
open Flare.Mill (trace double splice)
open Flare.Mill.Socket (Hit Quiet)
open Binary (age parse Move elapsed)
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track.Timing (ten warning)
local notation "program" => TrackSignal.table
local notation "tapeAt" => HiddenTile.Ivy.Fifo.line
set_option maxRecDepth 1800
set_option maxHeartbeats 80000
open Cantor (layout boost pace count address slot bundle delay row stride crossing)
open TrackSignal.West (Contact PairHit)


variable (P w : Word) (h j : Nat)
def tick := moment P w h j 139+1
def port := point P w h j 139-1
def changed := Flare.Copy.flip (run (row P w h) (tick P w h j)) (port P w h j)
def column := splice (trace (row P w h) 2) (trace (changed P w h j) 2) (tick P w h j)
def test (t : Nat) := run (changed P w h j) (t-tick P w h j)
def readingAt (t : Nat) : Row := fun i => test P w h j t (i+↑t)

theorem phaseWest : (38+port P w h j+39*↑(tick P w h j))%143=34 := by
  have := phase P w h j 139
  unfold port tick;omega

theorem west (l : j≤h) : Base (run (row P w h) (tick P w h j)) (port P w h j+7) 41 := by
  intro i b
  have q : run (row P w h) (tick P w h j)=run (panel P w h j 139) 1 := by
    rw [tick,run_add];rfl
  rw [q,(field P w h j 139 l).below 1 _ (by unfold port at b;omega)]
  exact Flare.same (by unfold port;omega)

theorem early (l : j≤h) (t : Nat) (g : t<tick P w h j) :
    trace (row P w h) 2 t=Flare.Mill.Socket.clock t := by
  by_cases v : Quota.window P w h
  · apply ((Cantor.route P w h).1 v).1.1
    have := bounded P w h j 139 l
    have a : Cantor.station P w h=Cantor.duration P w h+1+delay P w h := rfl
    have b := (Cantor.large P w h j l).2
    unfold Cantor.boost at b
    unfold Cantor.count at *
    unfold tick at g
    unfold Cantor.due Cantor.opening Lead.due;omega
  exact ((Cantor.route P w h).2 v).1 _

theorem veto (l : j≤h) :
    run (row P w h) (tick P w h j) (port P w h j)=true ∧ Quiet (column P w h j) := by
  have z : 20<port P w h j := by have := here P w h j 139 l;unfold port;omega
  refine ⟨(receipt P w h j l).2.1,?_⟩
  intro t
  rw [column,splice]
  split
  · exact early P w h j l _ (by omega)
  rw [trace,changed,Tide.change (west P w h j l) z,Flare.Mill.Socket.clock]
  have := phaseWest P w h j
  exact Flare.same (by omega)

private theorem drifting (x : Row) (n t : Nat) (a : Int) (l : n≤t) :
    Rightmost (fun i => run (Flare.Copy.flip (run x n) (a+↑n)) (t-n) (i+↑t)) (frame x t) a := by
  have e : Rightmost (Flare.Copy.flip (run x n) (a+↑n)) (run x n) (a+↑n) := by
    refine ⟨by simp [Flare.Copy.flip],?_⟩
    intro i d
    rw [Flare.Copy.flip,if_neg (by omega)]
  have z := e.after (t-n)
  rw [←run_add,Nat.add_sub_of_le l,show a+↑n+↑(t-n:Nat)=a+↑t by omega] at z
  exact ⟨z.1,fun i g => z.2 _ (by omega)⟩

theorem rightmost (t : Nat) (a : tick P w h j≤t) :
    Rightmost (readingAt P w h j t) (frame (row P w h) t) (address P w h j-2) := by
  have b : port P w h j=address P w h j-2+↑(tick P w h j) := by
    unfold port point tick;omega
  unfold readingAt test changed
  rw [b]
  exact drifting _ _ _ _ a

theorem unaltered (t : Nat) (a : tick P w h j≤t) (z : Int) (b : address P w h j+↑t≤z) :
    test P w h j t z=run (row P w h) t z := by
  have d := (rightmost P w h j t a).2 (z-↑t) (by omega)
  rwa [readingAt,frame,Int.sub_add_cancel] at d

theorem crossingIntact (l : j≤h) :
    test P w h j (crossing P w h j) (Cantor.site P w h j)=Quota.checked P w h := by
  rw [unaltered P w h j (crossing P w h j)
    (by have := bounded P w h j 139 l;have := Cantor.later P w h j l;unfold tick;omega)
    (Cantor.site P w h j) (Int.le_refl _),Cantor.sample]

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Aria
