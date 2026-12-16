import Rule30.TrackQuorumRead
import Rule30.TrackBeaconExtent
import Rule30.DoubleRelayBobbinTrackTwinSource

/-! Consequences for two literal universal eight-phase compilers and
the Latch interpreter. Every sufficiently large register input reports,
including every such input to a one-instruction infinite loop. -/
namespace Rule30.TrackQuorum
open DoubleRelay.Bobbin
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000

variable {A : Alarm} {cut h : Nat}

theorem Covers.fixed (ok : Covers Track.Fixed.source A cut h) :
    ∃N : Nat,∀ {m : Nat} (p : Fin m → Two.Instr (Fin m)) (s : Two.Config (Fin m)),N≤s.x →
      Heard A cut (Track.Fixed.encoding.row (Track.Fixed.input p s)) := by
  obtain ⟨N,f⟩ := ok.long
  refine ⟨8*N,fun {m} p s l => ?_⟩
  have t := TrackBeacon.Extent.fixed p s
  rw [Track.Fixed.input,Track.Fixed.tape,Track.Binary.input,Weave.length] at t
  exact f (Track.Binary.word Universal.program (Track.Fixed.start (Universal.number p s))) (by omega)

theorem Covers.twin (ok : Covers Track.Twin.Fixed.program A cut h) :
    ∃N : Nat,∀ {m : Nat} (p : Fin m → Two.Instr (Fin m)) (s : Two.Config (Fin m)),N≤s.x →
      Heard A cut (Track.Twin.Fixed.row p s) := by
  obtain ⟨N,f⟩ := ok.long
  refine ⟨8*N,fun {m} p s l => ?_⟩
  have t := TrackBeacon.Extent.small p s
  rw [Track.Twin.Fixed.seed,Track.Twin.input,Weave.length] at t
  exact f (Track.Twin.word Universal.program (Universal.initial p s)) (by omega)

theorem Covers.latch (ok : Covers Track.Latch.Fixed.program A cut h) :
    ∃N : Nat,∀n,N≤n →
      ¬Two.CM.Terminates Two.CM.example3 ⟨0,0,n⟩ ∧ Heard A cut (TrackLyric.Rays.board n) := by
  obtain ⟨N,f⟩ := ok.long
  refine ⟨8*N,fun n l => ⟨fun e => Nat.lt_irrefl 0 ((Two.CM.example3_result 0 n).mp e),?_⟩⟩
  have u : n≤(TrackLyric.Rays.tape n).length :=
    Nat.le_trans (TrackLyric.Epoch.stemBound n) (TrackLyric.Half.loop n).length_le
  let a := Track.Latch.Fixed.word (Two.CM.program Two.CM.example3)
    (Two.CM.start Two.CM.example3 ⟨0,0,n⟩)
  change n≤(Weave.input a).length at u
  rw [Weave.length] at u
  exact f a (by omega)

def loop : Fin 1 → Two.Instr (Fin 1) := fun _ => .incX 0
def infinite (n : Nat) := Track.Fixed.encoding.row (Track.Fixed.input loop ⟨0,n,0⟩)

theorem never (n : Nat) : ¬Track.Fixed.report (infinite n) := by
  rw [infinite,Track.Fixed.moving]
  rintro ⟨_,h⟩
  cases h

theorem Covers.falseAlarms (ok : Covers Track.Fixed.source A cut h) :
    ∃N : Nat,∀n,N≤n → ¬Track.Fixed.report (infinite n) ∧ Heard A cut (infinite n) := by
  obtain ⟨N,f⟩ := ok.fixed
  exact ⟨N,fun n l => ⟨never n,f loop ⟨0,n,0⟩ l⟩⟩

theorem paths {site : Nat → Int} (a : TrackLyric.Rays.crosses site) (g : Guess) (cut : Nat) :
    ∃N : Nat,∀n,N≤n →
      ¬Track.Fixed.report (infinite n) ∧ Heard (mismatch site g) cut (infinite n) := by
  obtain ⟨_,t⟩ := visits Track.Fixed.source a cut
  exact (t.covers g).falseAlarms

theorem rational (a b d : Nat) (c : Int) (l : a<b) (g : Guess) (cut : Nat) :
    ∃N : Nat,∀n,N≤n → ¬Track.Fixed.report (infinite n) ∧
      Heard (mismatch (TrackLyric.Rays.line a b d c) g) cut (infinite n) :=
  paths (TrackLyric.Rays.rational a b d c l) g cut

end Rule30.TrackQuorum
