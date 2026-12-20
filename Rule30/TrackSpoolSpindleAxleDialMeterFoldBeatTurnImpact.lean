import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatTurnCause
import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatTurnFixed

/-!
A diagnostic intervention on the actual generated next-letter mark,
not on a precomputed source input, toggles the scheduled moving pin.
The unedited controller and every later data-dependent observation
on the alternate continuation are certified separately.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Turn.Stock
open Ruler (frame)
open HiddenTile.Ivy.Fifo (Word)
open Watch.Four.Rail.Fifo.Compact
open DoubleRelay.Bobbin
open Guard (startTime sense)
open Bank (Mark)
set_option maxHeartbeats 1600000
set_option maxRecDepth 5900
set_option Elab.async false

structure Impact (s : Row) (x b : Bool) (u : Nat) (p : Int) (k : Nat) : Prop where
  before : u≤tick 1 k
  mark : Rule30.run s u p=b
  pin : readPin s k=(x ^^ b)
  cause : ∀d,let z := Guard.trial s u p d
    z p=d ∧ (∀i,i≠p → z i=Rule30.run s u i) ∧
    Rule30.run z (tick 1 k-u) (siteAt k+4)=(x ^^ d)

variable {z : Row} {e i : Int} {T L t : Nat} {b : Bool} {P : Word}

theorem impact (h : Mark z T t L i b) (g : Pulse.Blank z e) (o : 0≤e)
    (w : Row) (x y : Bool) :
    Impact (coupled z w e T sense x y) x b (1+t) (probe T sense.length t i)
      (polls T sense.length) := by
  have l : 0<sense.length := by decide
  have p := linked g o h.boot (Guard.logic.1 b) w x y
  have r (d : Bool) : ((!x) ^^ (decide (count sense d=0) && !Meter.value sense d))=(x ^^ d) := by
    change ((!x) ^^ Guard.test sense d)=(x ^^ d)
    rw [Guard.logic.2]
    cases x <;> cases d <;> rfl
  have a := space T l
  have j := h.early
  refine ⟨by unfold tick;unfold age at a;omega,rawMark h g o Guard.logic.1 w x y,p.pin.trans (r b),?_⟩
  intro d
  refine ⟨if_pos rfl,fun _ u=>if_neg u,?_⟩
  have q := after h g o Guard.logic.1 l w x y d (Nat.zero_le _) 4 (by decide)
  rw [Nat.add_zero,show ((4:Nat):Int)=4 by decide] at q
  refine q.symm.trans ((decode _ _ _).2.2.trans ?_)
  rw [signal,Guard.Stride.output,show decide (0=(count sense d).toNat)=decide (count sense d=0) by
      have u := Guard.logic.1 d
      apply Bool.eq_iff_iff.mpr;simp only [decide_eq_true_eq];omega]
  exact r d

def spot (P m : Word) :=
  probe (startTime P m) sense.length (Guard.age m) (Bank.probe P (Pass.depth m) (P.length+1) 0)

theorem test (m : Word) (f : Reel.Mask) (j : Nat) (s : P[0]?=some true)
    (w : Row) (x y : Bool) :
    Impact (build P m f j sense w x y) x (Tap.signal m j)
      (1+Guard.age m) (spot P m) (polls (startTime P m) sense.length) := by
  let D := Reel.echo P (Pass.depth m) f
  obtain ⟨p,o⟩ := Tap.accepted m j
  have r := Bank.selected (D:=D) (w:=m) p o s
  have a := (Axle.exterior (D:=D) (w:=m) (Tap.position m j) p o s).2
  exact impact r a (by omega) w x y

theorem Fixed.cause (i k : Nat) (w : Row) (x y : Bool) :
    let m := Tap.Fixed.word i k
    Impact (board i k sense w x y) x (Tap.Fixed.stepBit i k)
      (1+Guard.age m) (spot Track.Fixed.P m) (visit i k sense) :=
  test (Tap.Fixed.word i k) Tap.Fixed.mask Tap.Fixed.pin
    (Herald.starts Forecast.alphabet Forecast.control) w x y

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Turn.Stock
