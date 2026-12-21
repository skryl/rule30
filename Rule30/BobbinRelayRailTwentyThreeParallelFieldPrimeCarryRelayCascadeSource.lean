import Rule30.BobbinRelayRailTwentyThreeParallelFieldPrimeCarryRelayCascadeCredit

/-!
Count the value of the weighted program and all compact input bits
in single pulses. The actual count and the available continuation
refer to the same ordinary orbit.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

namespace Field.Pair.Prime.SixPulse.Command.Cascade.Head
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

open Trio.Logic (Prefix)
open Rule30.Complexity
open Positive (Plan Pin)

variable {α : Type}


def age (u : Tally.Program α) (p : Plan α) := Flag.Stem.fee u+13*p.length
def boundary (u : Tally.Program α) (p : Plan α) := Flag.Stem.width u+232*p.length

def source (a : α → Bool) (u : Tally.Program α) (p : Plan α) (s : Tape) :=
  Flag.Stem.feed a u (tape (cards (Flag.bits a p)) s)

theorem depth (u : Tally.Program α) (p : Plan α) : 1≤age u p := by
  unfold age Flag.Stem.fee
  omega

theorem room (u : Tally.Program α) (p : Plan α) : 2≤boundary u p := by
  unfold boundary Flag.Stem.width
  omega

theorem shape (a : α → Bool) (u : Tally.Program α) (p : Plan α) :
    Prefix (source a u p) (boundary u p) := by
  have h := (Flag.Stem.shape a u).thenDo (Flag.tiles (cards (Flag.bits a p)))
  rw [width,Flag.bits,List.length_map] at h
  exact h

theorem launch (a : α → Bool) (u : Tally.Program α) (p : Plan α) (s : Tape) :
    Weight.State (source a u p s) (boundary u p) (age u p+Flag.score a u p) 2 := by
  have w := Flag.Stem.shape a u
  have n : 2≤Flag.Stem.width u := by unfold Flag.Stem.width;omega
  have e := issue (Flag.bits a p) n (Flag.Stem.init a u _) (w.endAt (tape (cards (Flag.bits a p)) s))
  rw [show (Flag.bits a p).length=p.length by rw [Flag.bits,List.length_map]] at e
  rw [age,Flag.score,show Flag.Stem.fee u+13*p.length+
    (Tally.total a u+Flag.amount (Flag.bits a p))=
    Flag.Stem.fee u+Tally.total a u+13*p.length+Flag.amount (Flag.bits a p) by omega]
  exact e.1

theorem lead (a : α → Bool) (u : Tally.Program α) (p : Plan α) (s : Tape) :
    drop (steps (source a u p s) 2) (Flag.Stem.width u)=
      Switch.load (cards (Flag.bits a p)) (fillTrace Switch.two s) := by
  have g : 1≤Flag.Stem.fee u+Tally.total a u := by unfold Flag.Stem.fee;omega
  rw [source,Flag.warm (Flag.Stem.init _ _ _).pulses g,(Flag.Stem.shape a u).endAt,Switch.shifted]

end Field.Pair.Prime.SixPulse.Command.Cascade.Head
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
