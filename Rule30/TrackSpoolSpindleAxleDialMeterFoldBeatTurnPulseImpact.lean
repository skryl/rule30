import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatTurnImpact
import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatTurnPulseCause
import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatTurnPulseFixed

/-!
Two trials differ at exactly the generated next-letter mark.
They reach the same live counter value at the same time, but
one trial holds it while the other makes the selected signed write.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Turn.Pulse
open Ruler (frame)
open HiddenTile.Ivy.Fifo (Word)
open Watch.Four.Rail.Fifo.Compact
open DoubleRelay.Bobbin
open Guard (startTime sense)
open Bank (Mark)
open Packet (Has)
set_option maxHeartbeats 1600000
set_option maxRecDepth 6400
set_option Elab.async false

def Decision (z : Row) (k : Nat) (x y d : Bool) :=
  read z (site k)=prior x y k ∧ z (site k+4)=d ∧
    written z (site k)=(prior x y k+if d then stepBy x y else 0)%4

structure Impact (z : Row) (k t : Nat) (i : Int) (x y b : Bool) : Prop where
  before : t≤time k
  raw : Rule30.run z t i=b
  live : Update z k b x y
  causes : ∀d,let a := Guard.trial z t i d
    a i=d ∧ (∀r,r≠i → a r=Rule30.run z t r) ∧
    Decision (Rule30.run a (time k-t)) k x y d

variable {z : Row} {i e : Int} {x y b d : Bool} {k T L t : Nat} {P : Word}

theorem verdict (h : Has z (site k) 5
    (sample (init true x y) (k+(Meter.count sense d).toNat) k (Meter.value sense d)).bits) :
    Decision z k x y d := by
  have p : (sample (init true x y) (k+(Meter.count sense d).toNat) k (Meter.value sense d)).en=d := by
    rw [sample,State.release,enabled,
      show decide (k=k+(Meter.count sense d).toNat)=decide (Meter.count sense d=0) by
        have q := Guard.logic.1 d
        apply Bool.eq_iff_iff.mpr;simp only [decide_eq_true_eq];omega]
    cases d <;> rfl
  obtain ⟨a,u⟩ := operation h
  obtain ⟨g,f⟩ := counter x y k
  rw [amount,p] at u
  refine ⟨a.trans f,(sites h).2.2.2.2.1.trans p,u.trans ?_⟩
  change (State.value (exec (init true x y) k)+
    if d then (if (exec (init true x y) k).dir then 1 else 3) else 0)%4=_
  rw [f,g]
  simp [stepBy]

theorem impact (h : Mark z T t L i b) (g : Rule30.Pulse.Blank z e) (o : 0≤e)
    (w : Row) (x y : Bool) :
    Impact (coupled z w e T sense true x y) (Stock.polls T sense.length)
      (1+t) (Stock.probe T sense.length t i) x y b := by
  have l : 0<sense.length := by decide
  have a := Stock.space T l
  have j := h.early
  refine ⟨by unfold time tick;unfold age at a;omega,rawMark h g o Guard.logic.1 w true x y,
    (linked g o h.boot (Guard.logic.1 b) w true x y).update,?_⟩
  intro d
  refine ⟨if_pos rfl,fun _ u=>if_neg u,?_⟩
  have q := changed h g o Guard.logic.1 l w true x y d (Nat.zero_le _)
  dsimp only at q
  rw [Nat.add_zero] at q
  exact verdict q

theorem proof (m : Word) (f : Reel.Mask) (j : Nat) (s : P[0]?=some true)
    (w : Row) (x y : Bool) :
    Impact (build P m f j sense w true x y) (Stock.polls (startTime P m) sense.length)
      (1+Guard.age m) (Stock.spot P m) x y (Tap.signal m j) := by
  let D := Reel.echo P (Pass.depth m) f
  obtain ⟨p,o⟩ := Tap.accepted m j
  have r := Bank.selected (D:=D) (w:=m) p o s
  have a := (Axle.exterior (D:=D) (w:=m) (Tap.position m j) p o s).2
  exact impact r a (by omega) w x y

theorem Fixed.cause (i k : Nat) (w : Row) (x y : Bool) :
    let m := Tap.Fixed.word i k
    Impact (board i k w x y) (Stock.Fixed.visit i k sense) (1+Guard.age m)
      (Stock.spot Track.Fixed.P m) x y (Tap.Fixed.stepBit i k) :=
  proof (Tap.Fixed.word i k) Tap.Fixed.mask Tap.Fixed.pin
    (Herald.starts Forecast.alphabet Forecast.control) w x y

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Turn.Pulse
