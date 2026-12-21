import Rule30.BobbinRelayRailTwentyThreeParallelFieldPrimeCarryRelayReleaseWaveBand

/-!
The incoming clock holds the stock fixed. Its final 41 ticks
prepare the recurring receiver. Once active, every 27 ticks
restore exactly that receiver at a cut 41 rays farther west.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

namespace Field.Pair.Prime.SixPulse.Command.Release
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x a s : Tape} {n i j k l m r t : Nat} {b d u : Bool}

namespace Wave

theorem held : fillTrace cycle48.reverse supply=supply :=
  turn (by decide +kernel) (by decide +kernel)

theorem prepared : fillTrace (cycle48.take 41).reverse supply=band :=
  turn (by decide +kernel) (by decide +kernel)

theorem shifted : fillTrace Switch.two supply=tiles rowWord :=
  turn (by decide +kernel) (by decide +kernel)

theorem next : fillTrace lead.reverse (drop band 41)=band := by
  rw [shift]
  exact turn (by decide +kernel) (by decide +kernel)

theorem feed (i : Nat) : fillTrace (prefixAt i).reverse supply=band := by
  have fixed (k : Nat) : fillTrace (Twin.train cycle48.reverse [] k) supply=supply := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Twin.train,fill_append,ih,held]
  rw [prefixAt,Crystal.film,List.reverse_append,List.reverse_reverse,fill_append,
    fixed,prepared]

theorem arrive (h : watch x n i b) (d : drop x n=supply) :
    Future (steps x (date i)) n (gap b) ∧ drop (steps x (date i)) n=band := by
  rw [watch,←List.reverse_reverse (prefixAt i)] at h
  obtain ⟨p,g⟩ := Live.split h
  rw [List.length_reverse,length] at g
  rw [At,List.length_reverse,length] at p
  refine ⟨g,?_⟩
  rw [Repeat.before,p,d,feed]

end Wave
end Field.Pair.Prime.SixPulse.Command.Release

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
