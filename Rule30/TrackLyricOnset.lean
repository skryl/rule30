import Rule30.TrackLyricRelease

/-! The sender-side condition is independent of the sign of the
oscillator. Only the first armed transmission has to agree with
the queue. Later requests can all be ignored. -/
namespace Rule30.TrackLyric.Release
open HiddenTile.Ivy.Fifo (Word line)
open Sender (input Frequent East accepted)
open DoubleRelay.Bobbin.Track.Latch.Fixed (program correct)
set_option Elab.async false
set_option maxHeartbeats 650000
set_option maxRecDepth 1500

variable {P : CTS.Program} {u y : Word} {x : Row} {signal : Nat → Prop}
    {keep : Nat → Bool} {delay : Nat → Nat}

theorem cumulative (a : East x u y) (q : TrackDuet.Ongoing P u)
    (h : Onset P x u.length y.length keep delay signal) (i : Nat) :
    (∃j,j≤i ∧ signal j) ↔ ∃k,keep k=true ∧ (line P u k).length≤10 ∧
      Sender.delivered P x u.length y.length delay k≤i := by
  refine (earlier h i).trans ?_
  constructor
  · rintro ⟨j,l,e,k,b,rfl⟩
    exact ⟨k,b,(accepted a q k (delay k)).mp e,l⟩
  rintro ⟨k,b,e,l⟩
  exact ⟨_,l,(accepted a q k (delay k)).mpr e,k,b,rfl⟩

theorem existsSignal (a : East x u y) (q : TrackDuet.Ongoing P u)
    (h : Onset P x u.length y.length keep delay signal) :
    (∃j,signal j) ↔ ∃k,keep k=true ∧ (line P u k).length≤10 := by
  constructor
  · rintro ⟨j,l⟩
    obtain ⟨k,e,b,_⟩ := (cumulative a q h j).mp ⟨j,Nat.le_refl _,l⟩
    exact ⟨k,e,b⟩
  rintro ⟨k,e,b⟩
  obtain ⟨j,_,g⟩ := (cumulative a q h _).mpr ⟨k,e,b,Nat.le_refl _⟩
  exact ⟨j,g⟩

theorem decision (p : Two.CM.Table) (s : Two.CM.State)
    (a : East x (Sender.input p s) y)
    (h : Onset program x (Sender.input p s).length y.length keep delay signal)
    (f : Frequent keep) : (∃j,signal j) ↔ Two.CM.Terminates p s := by
  have g := correct (Two.CM.program p) (Two.CM.start p s)
  have q : TrackDuet.Ongoing program (Sender.input p s) := g.ongoing
  refine (existsSignal a q h).trans (Iff.trans ?_ ((Two.CM.correct p s).trans (Two.CM.partialRun p s)))
  constructor
  · rintro ⟨k,_,l⟩
    exact Classical.byContradiction (fun n => Nat.not_lt.mpr l (TrackAria.silence g n k))
  intro z
  obtain ⟨k,b⟩ := TrackAria.repeating g z
  obtain ⟨j,c⟩ := f k
  exact ⟨_,c,Nat.le_trans (Nat.le_of_eq (b j)) (by decide)⟩

end Rule30.TrackLyric.Release
