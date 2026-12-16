import Rule30.CopperSoloPair

/-! The only scheduled writes at the separate meter are a constant delay after actual high head samples. The first complete gap of a compiled input is always a cold one. -/
namespace Rule30.Copper.Solo
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass hiding gap
open HiddenTile.Ivy.Fifo (Word cursor line)
open Track (High)
open Track.Latch (machine Emitter initial seed table)
open Track.Latch.Clock (trace)
open Track.Latch.Bell (Tuned tick weight Adj valid Honest dates)
open TrackClock (gap starts strobes)
open ForwardLoom.Spur (heads)
open ForwardLoom.B75
open Rondo (Slot)
open Track.Latch.Bell (pin epoch rounds)
set_option Elab.async false
set_option maxRecDepth 6200

variable {P v : Word} {H : Prop} {i j k : Nat}

open Track.Latch.Bell (Lead First)

def marked (P v : Word) := Track.Latch.Bell.listen (sample (table P) (Weave.input v))
def pulses (P v : Word) (m : Nat) := clock P v (marked P v m)

theorem true_bit (h : Emitter P v H) (j : Nat) :
    sample (table P) (Weave.input v) j=true ↔ High (initial P v) j := by
  rw [actual (table P) (Weave.input v) (h.ongoing j),Track.Latch.Bell.head]

theorem read (h : Emitter P v H) :
    Honest P v (marked P v) ∧ First P v 0 (marked P v 0) := by
  have z : sample (table P) (Weave.input v)=Track.Latch.Bell.raw P v := by
    funext i
    exact Bool.eq_iff_iff.mpr ((true_bit h i).trans (Track.Latch.Bell.true_raw h i).symm)
  rw [marked,z,Track.Latch.Bell.listens]
  exact ⟨Track.Latch.Bell.honest h 0,(Track.Latch.Bell.selects h 0).1⟩

theorem high_only (h : Emitter P v H) (j : Nat) :
    (∃m,marked P v m=j) ↔ sample (table P) (Weave.input v) j=true := by
  obtain ⟨a,b⟩ := read h
  rw [true_bit h]
  constructor
  · rintro ⟨m,rfl⟩
    exact (a m).1
  intro y
  exact a.cover j (Nat.le_of_not_gt (fun z => b.2.2 j (Nat.zero_le _) z y)) y

theorem schedule (h : Emitter P v H) : Meter.Schedule (pulses P v) :=
  Track.Latch.Bell.subset (D:=clock P v) (r:=marked P v) (supplied P v) (read h).1

theorem primed (t : Tuned P) (h : Emitter P v H) (g : Lead v) :
    TrackClock.gap (pulses P v) 0%7=1 := by
  obtain ⟨e,f⟩ := read h
  have x := Track.Latch.Bell.start P g
  have a : marked P v 0=0 :=
    Nat.eq_zero_of_not_pos (fun y => f.2.2 0 (Nat.le_refl _) y x.1)
  have b : marked P v 1=8 := (e 0).unique (by rw [a];exact x)
  rw [TrackClock.gap,pulses,pulses,show 0+1=1 from rfl,b,a,difference t h x]
  decide +kernel

theorem spacing (h : Emitter P v H) (m : Nat) :
    pulses P v m=524287+time (table P) (Weave.input v) (marked P v m) ∧
      run ((installation (table P)).row (Weave.input v))
        (time (table P) (Weave.input v) (marked P v m))
        (position (table P) (Weave.input v) (marked P v m))=true :=
  ⟨rfl,(high_only h _).mp ⟨m,rfl⟩⟩

end Rule30.Copper.Solo
