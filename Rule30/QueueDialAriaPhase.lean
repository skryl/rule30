import Rule30.QueueDialAriaRun

/-! Two special installations of a clock are already present in the same bank. Phase 34 enables the direct veto. Phase 139 makes the western receipt a veto. -/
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


variable (P w : Word) (h j : Nat) (p : Int)
def lane := ((118*(p-38-address P w h j-40*↑(delay P w h)))%143).toNat
def moment := target P w h j (lane P w h j p)
def point := address P w h j+↑(moment P w h j p)
def panel := run (row P w h) (moment P w h j p)

theorem small : lane P w h j p<143 := by unfold lane;omega

theorem phase : (38+point P w h j p+39*↑(moment P w h j p))%143=p%143 := by
  unfold point moment target slot lane;omega

theorem distinct : lane P w h j 34≠lane P w h j 139 := by unfold lane;omega

theorem bounded (l : j≤h) : moment P w h j p<delay P w h+Cantor.count h := by
  unfold moment target
  exact Nat.add_lt_add_left (Cantor.window h l (small P w h j p)) _

theorem field (l : j≤h) : Base (panel P w h j p) (point P w h j p+50) (p+50) := by
  have z := Quota.west (Quota.ready (program P) (bundle P w h) (Quota.code P w h)
    (Cantor.cycles P w h) (Quota.time P w h))
  have a : Base (layout P w h).stage (Cantor.place P w h-169-32*↑(Cantor.duration P w h))
      (18-71*5-71*↑(Cantor.duration P w h)) := z
  intro i g
  have d := Cantor.distant P w h j
  have r := bounded P w h j p l
  have f : i+↑(slot j (lane P w h j p))<Cantor.place P w h-169-32*↑(Cantor.duration P w h) := by
    unfold Cantor.ray Cantor.launch Cantor.opening Cantor.anchor at d
    unfold point moment target at g
    unfold moment target at r
    omega
  have e : panel P w h j p=run (layout P w h).stage (slot j (lane P w h j p)) := by
    rw [panel,Cantor.installed,moment,target,run_add];rfl
  rw [e,a.below _ _ f]
  have y := phase P w h j p
  have b := Cantor.mod11 P w h
  unfold moment target delay at y
  exact Flare.same (by unfold Cantor.place Lead.pin;omega)

theorem bitAt (l : j≤h) (i : Int) (b : i<50) :
    panel P w h j p (point P w h j p+i)=Flare.bit (p+i) := by
  rw [field P w h j p l _ (by omega)]
  exact Flare.same (by omega)

theorem atPoint (l : j≤h) :
    panel P w h j p (point P w h j p)=Flare.bit p := by
  rw [field P w h j p l _ (by omega)]
  exact Flare.same (by omega)

theorem high (l : j≤h) : panel P w h j 139 (point P w h j 139)=true := by
  rw [atPoint _ _ _ _ _ l];decide

theorem clear (l : j≤h) :
    let x := panel P w h j 139
    let z := point P w h j 139
    x (z-2)=false ∧ x (z-1)=false ∧ x (z+1)=false ∧ x (z+2)=false ∧ x (z+3)=false := by
  dsimp only
  rw [show point P w h j 139-2=point P w h j 139+ -2 by omega,
      show point P w h j 139-1=point P w h j 139+ -1 by omega]
  repeat' rw [bitAt P w h j 139 l _ (by omega)]
  decide

theorem here (l : j≤h) : 65<point P w h j p := by
  have := Cantor.starting P w h j l
  unfold point moment target;omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Aria
