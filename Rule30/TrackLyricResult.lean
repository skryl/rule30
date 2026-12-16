import Rule30.TrackLyricPort

namespace Rule30.TrackLyric
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open HiddenTile.Ivy.Fifo (Word line config)
open ForwardLoom.B75
open Meter (Schedule good)
open TrackDuet (Film Dates blockTime Ongoing)
set_option Elab.async false
set_option maxHeartbeats 550000
open TrackAria (S ratio rank period beginAt)
open TrackDuet (Book boot issue Matches Tail)
open ForwardLoom.Spur (heads)

open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track
open Weave.Counter (Program)

variable {e : Encoding} (r : TrackAria.Fixed e)
    {m : Nat} (p : Program (Fin m)) (c : Two.Config (Fin m))

include r in
theorem loss {η : Lane} (a : Drop Latch.Fixed.program (Latch.Fixed.tape p c) η)
    (t : Nat) :
    showAfter Latch.Fixed.program (e.row (Latch.Fixed.tape p c)) η t →
      Halts (Two.step p) (Two.stopped p) c :=
  necessary (Latch.Fixed.correct p c) r a t

include r in
theorem interpreter {η : Lane} (a : Drop Latch.Fixed.program (Latch.Fixed.tape p c) η)
    (b : Fair η) (t : Nat) :
    showAfter Latch.Fixed.program (e.row (Latch.Fixed.tape p c)) η t ↔
      Halts (Two.step p) (Two.stopped p) c :=
  detects (Latch.Fixed.correct p c) r a b t

include r in
theorem script (f : Nat → Nat) (t : Nat) :
    showAfter Latch.Script.program (e.row (Latch.Script.tape p c)) (sparse f) t ↔
      Halts (Two.step p) (Two.stopped p) c :=
  detects (Latch.Script.correct p c) r (onTime _ _ f) (fair f) t

theorem assisted :
    ∃e : Encoding,TrackAria.Fixed e ∧
      ∀{m : Nat} (p : Program (Fin m)) (c : Two.Config (Fin m))
        (f : Nat → Nat) (t : Nat),
        showAfter Latch.Fixed.program (e.row (Latch.Fixed.tape p c)) (sparse f) t ↔
          Halts (Two.step p) (Two.stopped p) c := by
  obtain ⟨e,r⟩ := TrackAria.fixed
  exact ⟨e,r,fun p c f t => interpreter r p c (onTime _ _ f) (fair f) t⟩

end Rule30.TrackLyric
