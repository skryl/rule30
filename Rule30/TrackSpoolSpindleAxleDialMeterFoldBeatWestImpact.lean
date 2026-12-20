import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatWestTrial

/-!
Change the generated letter once and the live western command
sees the corresponding changed input. No edit is needed in the
original calculation.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West
open Rule30.Transit.West
open Ruler (frame)
open Bank (Mark)
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Watch.Four.Rail.Fifo.Compact
set_option maxRecDepth 6800
set_option maxHeartbeats 2700000
set_option Elab.async false

def point (P w : Word) (u : ListOf) (m : Nat) :=
  Guard.pin (Bank.probe P (Pass.depth w) (P.length+1) 0) (Guard.age w)
    (shift (Guard.startTime P w) m u.length)

structure Impact (x : Row) (u : ListOf) (w : Script) (b : Bool) (t : Nat) (p : Int) (r : Nat) :
    Prop where
  before : t<r
  raw : Rule30.run x t p=b
  live : Loaded x r w (Guard.test u b)
  edited : ∀d,Guard.trial x t p d p=d ∧ (∀i,i≠p → Guard.trial x t p d i=Rule30.run x t i) ∧
    Ready (trial x t p d r) r w (Guard.test u d)

variable {x : Row} {z : Int} {t T L m : Nat} {b : Bool} {u : ListOf} {P : Word}

theorem changed (h : Mark x T t L z b) (d : Bool) (s : safe u) (l : 0<m)
    (w : Script) :
    Ready (trial (join x T m u w) t (Guard.pin z t (shift T m u.length)) d
      (date T m u.length)) (date T m u.length) w (Guard.test u d) := by
  obtain ⟨a,q⟩ := across h.boot m u (s _)
  have k : 12∣T := by have := h.boot.2.1;unfold Station.Beats at this;omega
  have f := Guard.ahead T m u.length
  have p := Guard.sentAt (m:=m) h (s d) (Nat.le_refl T) k (by omega)
  have r := switch (Zero.pending q) a h.early (by omega) k
    (z:=z) (by have := h.place;omega) p w
  have e : decide (m*(count u d).toNat=0)=decide (count u d=0) := by
    have := s d
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,Nat.mul_eq_zero]
    omega
  rw [e] at r
  exact r

theorem effect (h : Mark x T t L z b) (s : safe u) (l : 0<m)
    (v : Script) :
    Impact (join x T m u v) u v b t (Guard.pin z t (shift T m u.length)) (date T m u.length) := by
  have q := Guard.ahead T m u.length
  have a := h.early
  have p := h.place
  refine ⟨by unfold date;omega,?_,feed h.boot (s _) l v,?_⟩
  · have e := (eastern x T m u v).front t (z+6) (by omega)
    rw [home,focus,view,frame,show -(shift T m u.length)+(z+6)+↑t=
        Guard.pin z t (shift T m u.length) by unfold Guard.pin;omega] at e
    exact e.trans h.raw
  intro d
  exact ⟨if_pos rfl,fun _ r=>if_neg r,changed h d s l v⟩

theorem observed (w : Word) (f : Reel.Mask) (j : Nat) (g : P[0]?=some true)
    (s : safe u) (l : 0<m) (v : Script) :
    Impact (build P w f j u m v) u v (Tap.signal w j) (Guard.age w) (point P w u m)
      (date (Guard.startTime P w) m u.length) := by
  let D := Reel.echo P (Pass.depth w) f
  obtain ⟨p,o⟩ := Tap.accepted w j
  have q := Bank.selected (D:=D) (w:=w) p o g
  exact effect q s l v

theorem Fixed.impact (x k : Nat) (s : safe u) (l : 0<m) (v : Script) :
    let w := Tap.Fixed.word x k
    Impact (board x k u m v) u v (Tap.Fixed.stepBit x k) (Guard.age w)
      (point Track.Fixed.P w u m) (contact x k u m) :=
  observed (Tap.Fixed.word x k) Tap.Fixed.mask Tap.Fixed.pin
    (Herald.starts Forecast.alphabet Forecast.control) s l v

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West
