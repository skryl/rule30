import Rule30.QueueDialGongPath

/-! Literal initial cells, ordinary ticks, and a persistent readable program header. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Gong
open Pulse (Word)
open Fast (Clock)
open Ruler (frame)
local notation "flow" => HiddenTile.Ivy.Fifo.line
open Flare (bit)
set_option maxRecDepth 3600
set_option maxHeartbeats 230000
set_option Elab.async false
local notation "meter" => Bearing.clock
local notation "bed" => Bearing.seed

local notation "unitClock" => Portico.unit
variable (p : CTS.Program) (w : Word)

theorem initial (i : Nat) (l : i<w.length) : (Bearing.code p).row w (2+↑i)=w[i] := by
  have g : i+1<(TrackOrigin.tag p w).length := by simp [TrackOrigin.tag];omega
  rw [Bearing.encoded,Bearing.seed,if_neg (by omega),show (2+↑i:Int)=↑(i+1:Nat)+1 by omega,
    TrackOrigin.tagBit p w (i+1) g]
  simp only [TrackOrigin.tag,List.getElem_cons_succ,List.getElem_append_left l]

theorem visit (t : Nat) :
    (unitClock p w).row t=frame ((Bearing.code p).row w) (1+t) := by
  rw [Clock.row,show (unitClock p w).P=1 from rfl,Nat.one_mul,Bearing.encoded,Ruler.add]
  rfl

theorem aperture (j : Nat) (x y : Row) :
    (unitClock p w).matchesAt x y j=true ↔
      ∀i>(unitClock p w).tap j,i≤Portico.cap p w → x i=y i := (unitClock p w).band ..

theorem plate (n : Nat) :
    (meter p w).table (data p).length
      ((unitClock p w).row (age p (Bearing.level p w) w n))=data p := by
  have h : (unitClock p w).row (age p (Bearing.level p w) w n)=
      (meter p w).row (release (3*n) (flow p w n)) := by
    rw [Clock.row,Clock.row,show (unitClock p w).P=1 from rfl,Nat.one_mul,age,release,
      Nat.pow_add,release,show (meter p w).P=2^Bearing.level p w from Bearing.power p w,
      Nat.mul_assoc]
    rfl
  rw [h]
  exact (meter p w).read (Bearing.loaded p w) _

theorem physical (n t m : Nat) (live : ∀i,flow p w i≠[])
    (arrived : path p (unitClock p w) (Bearing.level p w) w n t m) :
    (meter p w).table (data p).length (frame ((Bearing.code p).row w) (1+t))=data p ∧
    (exposes (unitClock p w) (Bearing.level p w+3*n) (frame ((Bearing.code p).row w) (1+t))=true
      ↔ (flow p w n).head?=some true) := by
  have h := (route p (unitClock p w) (Bearing.level p w) w rfl live ..).mp arrived
  rw [←visit,h.1,plate,age]
  cases e : flow p w n with
  | nil => exact False.elim (live n e)
  | cons b v => rw [head];simp

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Gong
