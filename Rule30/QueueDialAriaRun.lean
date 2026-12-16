import Rule30.QueueDialCantorResult
import Rule30.TrackWestContact

/-! Advance each candidate clock by 2^j strobes. A command now places its true raw head voltage at the old appointment. -/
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


variable (P w : Word) (h j t : Nat)
def preload (h j : Nat) := Cantor.waitAt h j-2^j
def clock := Cantor.reader (boost P w h) (layout P w h) w (slot j t) (preload h j)
def date (k : Nat) := slot j t+pace P w h*(preload h j+age k (tapeAt (program P) w k))
def showAt (v : Word) := slot j t+pace P w h*(preload h j+age j v+2^j)
def target := delay P w h+slot j t

theorem preloadEq (l : j≤h) : preload h j+2^j=Cantor.waitAt h j := by
  have a := Nat.pow_le_pow_right (by decide : 0<2) l
  unfold preload Cantor.waitAt Cantor.height Cantor.epoch
  rw [Nat.pow_add,show 2^30=1073741824 by decide];omega

theorem recentered (l : j≤h) (k : Nat) :
    date P w h j t k+stride P w h j=Cantor.instant P w h j t k := by
  rw [date,stride,Cantor.instant,Nat.add_assoc,←Nat.mul_add,Nat.add_right_comm,preloadEq h j l]

theorem sense (v : Word) (l : j≤h) :
    showAt P w h j t v=target P w h j t ↔ v=ten := by
  have y : age j ten=Cantor.epoch j := by rw [age,Track.Timing.ten_body,Nat.mul_comm];rfl
  rw [showAt,Nat.add_right_comm (preload h j),preloadEq h j l,target,Cantor.factor,
    Nat.add_comm _ (slot j t),Nat.add_left_cancel_iff]
  constructor
  · intro e
    have b := Nat.eq_of_mul_eq_mul_left (Cantor.large P w h j l).1 e
    have d : age j v=age j ten := by rw [y];have := Cantor.offset h j l;omega
    rw [age,age] at d
    have := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) d
    exact Binary.injective _ _ (by omega)
  intro e
  rw [e,y,Cantor.offset h j l]

theorem showing :
    date P w h j t j+stride P w h j=showAt P w h j t (tapeAt (program P) w j) := by
  rw [date,stride,showAt,Nat.add_assoc,←Nat.mul_add]

theorem ready (l : j≤h) (u : t<143) : Binary.Loaded (clock P w h j t) (program P) :=
  Cantor.loaded _ (layout P w h) w _ _ rfl (Cantor.window h l u)

theorem rank : (clock P w h j t).tap (j+1)=address P w h j := Cantor.tap _ _ _ _ _ _

theorem view (k : Nat) (a : live (program P) w k) :
    (clock P w h j t).row (elapsed (program P) w k)=frame (row P w h) (date P w h j t k) := by
  rw [Cantor.installed]
  exact Cantor.active _ (layout P w h) w (slot j t) (preload h j) k a

theorem header (l : j≤h) (u : t<143) (i : Nat) (g : i<(raw (program P)++w).length) :
    let r := (clock P w h j t).d+↑i
    frame (row P w h) (slot j t) r=(raw (program P)++w)[i] ∧
    frame (row P w h) (date P w h j t 0) r=(raw (program P)++w)[i] := by
  intro r
  have z := view P w h j t 0 (fun _ e => False.elim (by omega))
  have y : elapsed (program P) w 0=0 := Nat.sub_self _
  rw [y,Clock.zero] at z
  rw [←z,Cantor.installed]
  exact Cantor.physical (boost P w h) (layout P w h) w _ (preload h j) rfl (Cantor.window h l u) i g

theorem reading (k : Nat) (a : live (program P) w k) :
    ∀n v,parse (clock P w h j t) (raw (program P)).length (frame (row P w h) (date P w h j t k)) n v=true ↔
      k=n ∧ v=tapeAt (program P) w k := by
  rw [Cantor.installed]
  exact Cantor.parsed (boost P w h) (layout P w h) w (slot j t) (preload h j) k a

theorem motion (l : j≤h) (u : t<143) (k : Nat) (a : live (program P) w (k+1)) :
    ∃s,0<s ∧ (∀d,Move (clock P w h j t) (shape (program P)) (frame (row P w h) (date P w h j t k)) d ↔ d=s) ∧
      date P w h j t k+pace P w h*s=date P w h j t (k+1) := by
  rw [Cantor.installed]
  exact Cantor.advance (boost P w h) (layout P w h) w _ (preload h j) rfl (Cantor.window h l u) k a

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Aria
