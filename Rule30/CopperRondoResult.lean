import Rule30.CopperRondoCycle

/-! Exact detection on the fixed Script language from a suffix of the unlabelled high-only clock. For Mirror each accepted rank can be used in a separately prepared Minuet installation. -/
namespace Rule30.Copper.Rondo
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass hiding gap
open HiddenTile.Ivy.Fifo (Word cursor line)
open Track (High)
open Track.Latch (machine Emitter initial seed table)
open Track.Latch.Clock (trace)
open Track.Latch.Bell (Tuned tick weight Adj valid Honest dates)
open TrackClock (gap starts strobes)
open ForwardLoom.Spur (heads)
set_option Elab.async false
set_option maxRecDepth 6200

variable {P v : Word} {H : Prop} {i j k : Nat}

open Track.Latch.Bell (indices honest)
def stream (P v : Word) (b : Bool) (start : Nat) :=
  dates P v b (indices P v start)

theorem script {n : Nat} (p : Fin n → Two.Instr (Fin n)) (s : Two.Config (Fin n))
    (b : Bool) (start N : Nat) :
    (∃m,N≤m ∧ ∀l,pulse b (stream Track.Latch.Script.P
      (Track.Latch.Script.word p s) b start) (m+l) ↔ l%4=0) ↔
      Halts (Two.step p) (Two.stopped p) s :=
  recover Track.Latch.Bell.tuned (Track.Latch.Script.correct p s)
    (honest (Track.Latch.Script.correct p s) start) b N

theorem detects (t : Tuned P) (h : Emitter P v H) (b : Bool) (start N : Nat) :
    (∃m,N≤m ∧ pulse b (stream P v b start) m) ↔ H := by
  constructor
  · rintro ⟨m,_,g⟩
    exact sound h ((match_pair t h (honest h start) b m).mp g)
  intro y
  obtain ⟨m,l,w⟩ := (recover t h (honest h start) b N).mpr y
  exact ⟨m,l,(w 0).mpr rfl⟩

def word (x y : Nat) := Track.Latch.Script.word Track.Mirror.program (Track.Mirror.start x y)

theorem contact (x y start m : Nat) (b : Bool)
    (a : pulse b (stream Verse.P (word x y) b start) m) :
    let j := indices Verse.P (word x y) start m
    Minuet.Contact x y j ∧ j%20=0 ∧ j%8=(Weave.slot b).val := by
  have g := Track.Latch.Script.correct Track.Mirror.program (Track.Mirror.start x y)
  have u := (match_pair Track.Latch.Bell.tuned g (honest g start) b m).mp a
  exact ⟨Minuet.send ⟨b,u⟩,Minuet.aligned_half g Minuet.valid ⟨b,u⟩,align g u⟩

end Rule30.Copper.Rondo
