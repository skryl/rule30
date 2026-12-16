import Rule30.QueueDialCantorSignal

/-! On each candidate tap, one of the 143 literal clock copies has the phase needed for a single-cell veto. The stationary veto is independent of the candidate rank. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Cantor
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


variable (P w : Word) (h j : Nat)
def lane := ((118*(34-38-address P w h j-40*↑(delay P w h)))%143).toNat
def moment := delay P w h+slot j (lane P w h j)
def point := address P w h j+↑(moment P w h j)
def changed := Flare.Copy.flip (run (row P w h) (moment P w h j)) (point P w h j)
def column := splice (trace (row P w h) 2) (trace (changed P w h j) 2) (moment P w h j)
def trial (t : Nat) := run (changed P w h j) (t-moment P w h j)
def altered (t : Nat) : Row := fun i => trial P w h j t (i+↑t)

theorem small : lane P w h j<143 := by unfold lane;omega

theorem phase : (38+point P w h j+39*↑(moment P w h j))%143=34 := by
  unfold point moment slot lane;omega

theorem unique (t : Nat) (l : t<143)
    (g : (38+address P w h j+40*↑(delay P w h+slot j t:Nat))%143=34) :
    t=lane P w h j := by unfold slot at g;unfold lane;omega

theorem range (l : j≤h) : moment P w h j<delay P w h+count h := by
  unfold moment
  exact Nat.add_lt_add_left (window h l (small P w h j)) _

theorem field (l : j≤h) : Base (run (row P w h) (moment P w h j)) (point P w h j+7) 41 := by
  have z := Quota.west (Quota.ready (program P) (bundle P w h) (Quota.code P w h)
    (cycles P w h) (Quota.time P w h))
  have a : Base (layout P w h).stage (place P w h-169-32*↑(duration P w h))
      (18-71*5-71*↑(duration P w h)) := z
  intro i g
  have d := distant P w h j
  have r := range P w h j l
  have f : i+↑(slot j (lane P w h j))<place P w h-169-32*↑(duration P w h) := by
    unfold ray launch opening anchor at d
    unfold point moment at g
    unfold moment at r
    omega
  have e : run (row P w h) (moment P w h j)=run (layout P w h).stage (slot j (lane P w h j)) := by
    rw [installed,moment,run_add];rfl
  rw [e,a.below _ _ f]
  have y := phase P w h j
  have b := mod11 P w h
  unfold moment delay at y
  exact Flare.same (by unfold place Lead.pin;omega)

theorem early (l : j≤h) (t : Nat) (g : t<moment P w h j) :
    trace (row P w h) 2 t=Flare.Mill.Socket.clock t := by
  by_cases v : Quota.window P w h
  · apply ((route P w h).1 v).1.1
    have := range P w h j l
    have a : station P w h=duration P w h+1+delay P w h := rfl
    have b := (large P w h j l).2
    unfold boost at b
    unfold count at *
    unfold due opening Lead.due;omega
  exact ((route P w h).2 v).1 _

theorem veto (l : j≤h) :
    run (row P w h) (moment P w h j) (point P w h j)=true ∧ Quiet (column P w h j) := by
  have z : 65<point P w h j := by have := starting P w h j l;unfold point moment;omega
  refine ⟨?_,?_⟩
  · rw [field P w h j l _ (by omega),Flare.same (j:=34) (by omega)];decide
  intro t
  rw [column,splice]
  split
  · exact early P w h j l _ (by omega)
  rw [trace,changed,Tide.change (field P w h j l) (by omega),Flare.Mill.Socket.clock]
  have := phase P w h j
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

theorem frontAt (t : Nat) (l : moment P w h j≤t) :
    Rightmost (altered P w h j t) (frame (row P w h) t) (address P w h j) := by
  exact drifting (row P w h) (moment P w h j) t (address P w h j) l

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Cantor
