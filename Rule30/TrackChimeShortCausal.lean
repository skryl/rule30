import Rule30.TrackChimeShortInterrupt

/-! The site for the diagnostic edit can be found by listening
to the first station alone. No tap search or expected head enters it. -/
namespace Rule30.TrackChime.Short
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin.Track hiding frame
set_option Elab.async false
set_option maxHeartbeats 1500000

def faster (x : Row) (t q : Nat) := decide (lossAt x t q<lossAt x (t+35*q) q)
def switched (x : Row) (t q : Nat) :=
  durationAt (altered x t (lossAt x t q) (35*q)) q

variable {P w : Word} {H : Prop}

theorem unequal (P w : Word) (i : Nat) :
    initialLoss P w i≠finalLoss P w i ∧
    min (initialLoss P w i) (finalLoss P w i)=lag P w i := by
  have e := (ages P w i).2.1
  unfold initialLoss finalLoss duration
  cases TrackTriplet.samples P w i <;> simp <;> omega

theorem direct (h : Latch.Emitter P w H) (i r : Nat) :
    faster (row P w) (visit P w i r) (period P w i)=TrackTriplet.samples P w i := by
  have v := times h i r
  rw [faster,←partner,v.1,v.2]
  exact Bool.eq_iff_iff.mpr ((decide_eq_true_iff).trans (earlier P w i))

theorem change (h : Latch.Emitter P w H) (i r : Nat) :
    switched (row P w) (visit P w i r) (period P w i)=lag P w i := by
  have a := firstBounds P w i
  have z := (losses h i r).2
  rw [partner] at z
  have b := unequal P w i
  have v := earliest _ _ _ _ _ (by omega) a.1 z b.1
  rw [switched,(times h i r).1,←b.2]
  exact exactWait (by omega) v (by omega)

theorem speeds (h : Latch.Emitter P w H) (i r : Nat) :
    switched (row P w) (visit P w i r) (period P w i)<
      lossAt (row P w) (partner P w i r) (period P w i) ↔
      TrackTriplet.samples P w i=true := by
  rw [change h,(times h i r).2,←earlier,←(unequal P w i).2]
  omega

theorem untouched (h : Latch.Emitter P w H) (i r : Nat) :
    switched (row P w) (visit P w i r) (period P w i)=
      lossAt (row P w) (partner P w i r) (period P w i) ↔
      TrackTriplet.samples P w i=false := by
  rw [change h,(times h i r).2,←Bool.not_eq_true,←earlier,←(unequal P w i).2]
  omega

end Rule30.TrackChime.Short
