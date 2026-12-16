import Rule30.DoubleRelayBobbinTrackPostGenerated

/-! A selected triple has an on-orbit interpretation using two
earlier moving reads and one fixed recurring detector. Three fixed
detectors instead require three separately mounted rows here. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Landing
open HiddenTile.Ivy.Fifo (Word)
open TrackLanding (Slot site date)
open TrackTriplet (init stream)
open TrackChime.Courier
set_option Elab.async false

variable {P w : Word} {H : Prop} (h : Latch.Emitter P w H)

def single (P w : Word) (a : Slot) (i : Nat) :=
  let x := receiver P w (i+20) a
  run x (date P w i a) (site P w i a)=true ∧
  run x (date P w (i+10) a) (site P w (i+10) a)=true ∧ repeats Sink.alarm x

def separate (P w : Word) (a : Slot) (i : Nat) :=
  repeats Sink.alarm (receiver P w i a) ∧
  repeats Sink.alarm (receiver P w (i+10) a) ∧
  repeats Sink.alarm (receiver P w (i+20) a)

include h

theorem separate_iff (a : Slot) (i : Nat) :
    separate P w a i ↔ Triple (Latch.initial P w) i := by
  rw [separate,(detection i a h).1,(detection (i+10) a h).1,(detection (i+20) a h).1,
    TrackTriplet.high,TrackTriplet.high,TrackTriplet.high]
  rfl

theorem single_iff (a : Slot) (i : Nat) :
    single P w a i ↔ Triple (Latch.initial P w) i := by
  dsimp only [single]
  rw [(detection (i+20) a h).1,TrackTriplet.high]
  unfold receiver
  rw [prior _ _ _ h i _ (by omega),prior _ _ _ h (i+10) _ (by omega),
    TrackTriplet.high,TrackTriplet.high]
  rfl

theorem late (cut : Nat) : (∃i,cut≤i ∧ Triple (Latch.initial P w) i) ↔ H := by
  constructor
  · rintro ⟨i,_,g⟩
    exact h.explicit.mp ⟨i,g⟩
  intro g
  obtain ⟨j,e⟩ := h.stable g
  exact ⟨j+40*cut,by omega,(e cut).2⟩

theorem both (a : Slot) (cut : Nat) :
    ((∃i,cut+(init w).length≤i ∧ single P w a i) ↔ H) ∧
    ((∃i,cut+(init w).length≤i ∧ separate P w a i) ↔ H) := by
  simp only [single_iff h,separate_iff h,late h,and_self]

end Rule30.DoubleRelay.Bobbin.Track.Post.Landing

namespace Rule30.DoubleRelay.Bobbin.Track.Post.Script
open Landing
open TrackLanding (Slot site date)
open TrackTriplet (init stream)
open TrackChime.Courier
open Latch.Script (P word correct)
set_option Elab.async false

variable {n : Nat} (p : Fin n → Two.Instr (Fin n)) (s : Two.Config (Fin n)) (a : Slot)

theorem selected (i : Nat) (l : (init (word p s)).length≤i) :
    let x := receiver P (word p s) i a
    let t := date P (word p s) i a
    let u := site P (word p s) i a
    (∀j : Int,0≤j → x j=TrackUniform.row P (word p s) j) ∧
    (∃j<i,written P (word p s) i j (run x t u) ∧
      ∀r : Slot,date P (word p s) j r<t ∧ run x (date P (word p s) j r)
        (site P (word p s) j r)=true) ∧
    (repeats Sink.alarm x ↔ run x t u=true) ∧
    (repeats Sink.alarm (Quiet.Beam.veto x t u) ↔ run x t u=false) := by
  dsimp only
  have h := correct p s
  refine ⟨literal i a _ h,previous h l a _,?_⟩
  have e := detection i a h
  have f : run (receiver P (word p s) i a) (date P (word p s) i a) (site P (word p s) i a)=
      stream P (word p s) i := Landing.prior i a _ h i a (by omega)
  rw [f]
  exact ⟨e.1,e.2.2⟩

theorem tests (cut : Nat) :
    ((∃i,cut+(init (word p s)).length≤i ∧ single P (word p s) a i) ↔
      Halts (Two.step p) (Two.stopped p) s) ∧
    ((∃i,cut+(init (word p s)).length≤i ∧ separate P (word p s) a i) ↔
      Halts (Two.step p) (Two.stopped p) s) :=
  both (correct p s) a cut

end Rule30.DoubleRelay.Bobbin.Track.Post.Script
