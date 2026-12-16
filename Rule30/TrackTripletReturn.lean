import Rule30.TrackTripletMatch

namespace Rule30.TrackTriplet
open DoubleRelay.Bobbin.Track
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass.Queue
open HiddenTile.Ivy.Fifo (Word line cursor)
open ForwardLoom.Spur
open TrackClock
open Latch (table)
set_option Elab.async false

variable {P w u v : Word} {i j k d m n : Nat} {b : Bool} {H : Prop}

open TrackChime (next value adjacent adjust)

theorem start (h : Latch.Emitter P w H)
    (s : iterateSource CTS.next (Latch.initial P w) i=Latch.seed P) :
    i%8=0 ∧ (first w+moment P w i)%35=31 := by
  have f : i%8=0 := by rw [←Latch.Clock.phase h i,s];rfl
  refine ⟨f,?_⟩
  have a : first w + (arm P w i).elapsed=launch (3*i) (rest P w i) :=
    (Walker.follows (table P) (init w) i (h.ongoing i)).1
  have e : rest P w i = init [false] := congrArg CTS.Config.tape s
  rw [moment,←Nat.add_assoc,a,e,formula,headSkip,
    Nat.mul_comm 3 (2^(3*i)),←Nat.mul_add,Nat.mul_mod,TrackChime.twelve (by omega)]
  decide +kernel

theorem firstLock (h : Latch.Emitter P w H)
    (s : iterateSource CTS.next (Latch.initial P w) i=Latch.seed P)
    (p : d%35=adjust w) : arrival P w d i%35=26 := by
  have := (start h s).2
  rw [arrival,physical,Nat.add_mod,scaled,p]
  change (11*first w%35+11*moment P w i%35)%35=26
  omega

theorem terminal (h : Latch.Emitter P w H)
    (s : iterateSource CTS.next (Latch.initial P w) i=Latch.seed P)
    (t : Triple (Latch.initial P w) i) (d : Nat) :
    let y := arrival P w d
    close (pulses P w d) (y i) (y (i+10)) (y (i+20)) ∧
      rhythm (y i) (y (i+10)) (y (i+20)) := by
  dsimp only
  have f := (start h s).1
  have a := isolated P w ((high ..).mpr t.1) ((high ..).mpr t.2.1)
  have b : next (stream P w) (i+10) (i+20) :=
    isolated P w ((high ..).mpr t.2.1) ((high ..).mpr t.2.2)
  refine ⟨⟨(heard h ..).mpr a,(heard h ..).mpr b⟩,?_⟩
  rw [rhythm,timing h d a,timing h d b,f,Nat.add_sub_cancel_left,
      show (i+10)%8=2 by omega,show i+20-(i+10)=10 by omega]
  change 11*value 0 0 10%35=32 ∧ 11*value 0 2 10%35=3
  decide +kernel

end Rule30.TrackTriplet
