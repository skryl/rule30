import Rule30.TrackChorusOrigin

namespace Rule30.TrackChorus
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open TrackBeacon (Word clock)
set_option Elab.async false
set_option maxHeartbeats 400000
open TrackNeedle hiding State origin input
open TrackStripe (input edge depth origin raw Marker)
open TrackNative (delay rank)
open HiddenTile.Ivy.Fifo (line config)
open ForwardLoom.Spur (heads)
open TrackClock (gap accepts hit strobes reports)
open TrackStack (Cycle Aligned UnitState Boot tape)
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track
open Weave.Counter (Program)

variable {Q w : Word} {H : Prop} (g : Latch.Emitter Q w H)

noncomputable def marksAtZero (Q w : Word) (i : Nat) : Bool := by
  classical exact decide (Mark (trace Q w) i)

include g in
theorem equality : marksAtZero Q w=Copper.Carillon.interval (TrackClock.train Q w) := by
  classical
  funext i
  apply Bool.eq_iff_iff.mpr
  rw [marksAtZero,decide_eq_true_eq,accepted g,Copper.Carillon.interval]
  unfold TrackClock.accepts
  exact decide_eq_true_iff.symm

include g in
theorem feeds : Copper.Carillon.Feeds Q w (marksAtZero Q w) := by
  rw [equality g]
  exact Copper.Carillon.gaps g false

/- This consequence uses Carillon's separate station supplied the
observed marks in command order. It is not a same-orbit connection. -/
include g in
theorem station (e : Row) :
    (∃t,Copper.Carillon.listen (Copper.Carillon.start (marksAtZero Q w) e) t) ↔ H := by
  constructor
  · rintro ⟨t,v⟩;exact Copper.Carillon.authentic g (feeds g).1 e v
  intro h
  obtain ⟨j,d⟩ := (Copper.Carillon.recurring g (feeds g) e).mpr h
  exact ⟨_,(d _ (Nat.le_refl _)).mpr ⟨0,by omega⟩⟩

variable {m : Nat} (p : Program (Fin m)) (c : Two.Config (Fin m))

theorem supplied (e : Row) :
    let s := marksAtZero Latch.Fixed.P (Latch.Fixed.word p c)
    (∃j,Copper.Carillon.Cadence (Copper.Carillon.start s e) j) ↔
      Halts (Two.step p) (Two.stopped p) c :=
  Copper.Carillon.recurring (Latch.Fixed.correct p c) (feeds (Latch.Fixed.correct p c)) e

theorem scriptStation (e : Row) :
    let s := marksAtZero Latch.Script.P (Latch.Script.word p c)
    (∃t,Copper.Carillon.listen (Copper.Carillon.start s e) t) ↔
      Halts (Two.step p) (Two.stopped p) c :=
  station (Latch.Script.correct p c) e

end Rule30.TrackChorus
