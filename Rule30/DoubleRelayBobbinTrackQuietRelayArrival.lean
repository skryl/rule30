import Rule30.DoubleRelayBobbinTrackQuietRelayMerge

/-! Literal column and intervention statements for any selected
command, including the generated letters beyond the input. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Quiet.Relay.Meet
open HiddenTile.Ivy.Fifo (Word line)
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open TrackBeacon (clock)
set_option Elab.async false

variable (p : CTS.Program) (w : Word) (r : Nat → Nat) (k n : Nat) (pol : Bool)
local notation "I" => half p w r k
local notation "Y" => channel p w r k n pol
local notation "B" => List.headD (line p w k) false

theorem finite (l : 1≤k) :
    (∀j<Solo.Gate.bound (endTick (gap k) I) n,Y j=Quick.Seven.Library.Steer.wall 0 j) ∧
    (∀j>shift p w r k n,Y j=false) := by
  constructor
  · intro j g
    have h := Solo.Gate.lower (endTick (gap k) I) n Y j g
    exact (congrFun (arranged (pair p w r k n pol l).window) j).symm.trans h
  intro j g
  have f := margin k
  unfold shift at g
  have q := (version p w r k n pol 0).2 j (by omega)
  have d := upper (gap k) n I (source p w r k n pol) 0 j (by omega)
  have z : clock.d=0 := rfl
  rw [q,run,run,raw,warm,clock.fixed _ _ (by unfold shift;omega)] at d
  exact d.trans (show TrackBeacon.pair (j-shift p w r k n)=false from
    decide_eq_false (by unfold shift;omega))

theorem dispatch (l : 1≤k) :
    let a := Welcome.arrival (endTick (gap k) I) n
    (B=pol →
      Welcome.five (Welcome.line Y) (a+43) ∧
      (∀s<a+43,¬Welcome.five (Welcome.line Y) s) ∧
      Tow.Chime.trip (fun s => run Y s 0) (a+73+215)) ∧
    (B≠pol → Welcome.quiet Y) := by
  intro a
  have h := alarm p w r k n pol l
  constructor
  · intro e
    have q := h.2.1 (beq_iff_eq.mpr e)
    exact ⟨q.first.1,q.first.2,q.accept.signal.1⟩
  intro g
  exact h.2.2 (Bool.eq_false_iff.mpr (fun f => g (beq_iff_eq.mp f)))

theorem causal (l : 1≤k) (a : gap k%4=0) :
    let d := gap k
    let T := endTick d I
    let J := Solo.Gate.port T n
    let c := fun s => merged d n I Y s 73
    run Y (T-2) J= !(B == pol) ∧
    run Y T J=run Y (T-2) J ∧
    c=(fun s => edit d n I Y s 73) ∧
    ((∃s,Welcome.five c s) ↔ B≠pol) := by
  have h := pair p w r k n pol l
  have g := read p w r k n pol l
  have e := (collision p w r k n pol l a).2.2
  exact ⟨e,g.2.1.trans e.symm,h.same a,(h.cancel a).trans (not_congr g.2.2)⟩

theorem unmodified (l : 1≤k) (a : gap k%4=0) :
    let y := channel p w r k n true
    (∀s,run y (s+1) (position k s+shift p w r k n+1)=Quiet.ray (board w) k s) ∧
    (Welcome.seen y ↔ B=true) := by
  intro y
  refine ⟨fun s => ?_,(read p w r k n true l).2.2⟩
  have f := point p w r k n true s (position k s) (Int.le_refl _)
  simpa [calibrate,accept,a] using f

end Rule30.DoubleRelay.Bobbin.Track.Quiet.Relay.Meet
