import Rule30.FlareBeamReceipt
import Rule30.FlareBeamCases

/-! Many separate experiments on one input. The merge here is a mathematical union, not a physical OR. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Beam
open Center (word_bit)
open Center.Reverse (short crop)
open Center.Reverse renaming word → wrd
open DoubleRelay.Bobbin.Track
set_option Elab.async false
variable {x y : Row} {t u n m i j k r : Nat} {a : Int} {b : Bool}

open HiddenTile.Ivy.Fifo (Word)
open TrackLanding (Slot)
variable {P w : Word} {H : Prop} {s : Slot}

def union (P w : Word) (t : Nat) :=
  ∃i,Column.Heartbeat.breaks (receiver P w i) t

theorem scheduled (h : Latch.Emitter P w H) :
    union P w=TrackLanding.high P w (choose P w) := by
  funext t
  apply propext
  unfold union TrackLanding.high
  apply exists_congr
  intro i
  rw [pulse h,TrackLanding.physical h,TrackUniform.read h,TrackTriplet.valid h]
  exact Iff.rfl

theorem recognition (h : Latch.Emitter P w H) :
    TrackChime.Trio.locked (union P w) ↔ H := by
  rw [scheduled h,TrackLanding.detect h]

theorem script (q : Fin n → Two.Instr (Fin n)) (s : Two.Config (Fin n)) :
    TrackChime.Trio.locked (union Latch.Script.P (Latch.Script.word q s)) ↔
      Halts (Two.step q) (Two.stopped q) s :=
  recognition (Latch.Script.correct q s)

theorem grid (h : Latch.Emitter P w H) {t : Nat} (u : union P w t) : t%2097152=0 := by
  rw [scheduled h] at u
  obtain ⟨i,_,rfl⟩ := u
  exact TrackLanding.grid h i _

theorem later (h : Latch.Emitter P w H) (g : i<j) : due P w i<due P w j :=
  TrackLanding.ordered h g _ _

theorem through (h : Latch.Emitter P w H) (i : Nat) (q : j≤i) (s : Slot) :
    run (receiver P w i) (TrackLanding.date P w j s)
      (TrackLanding.site P w j s+shift P w i (choose P w i))=TrackTriplet.stream P w j :=
  preserved h q _ _

theorem bare (h : Latch.Emitter P w H) (l : 85≤i) :
    Quiet.Beam (receiver P w i) (atTick P w i) (atSite P w i)
      (TrackTriplet.stream P w i) 386 := by
  let s := choose P w i
  have e := extended (r:=386) h i s (by omega)
  apply beam
  unfold launchRow
  refine ⟨?_,?_⟩
  · rw [translate,shift,show place P w i s-(place P w i s-TrackLanding.site P w i s)=
      TrackLanding.site P w i s by omega]
    exact e.1
  intro j g y
  rw [translate,shift]
  dsimp only [s] at e
  exact e.2 _ (by omega) (by omega)

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Beam
