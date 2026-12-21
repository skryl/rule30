import Rule30.BobbinRelayRailTwentyThreeParallelFieldCrystalPort
import Rule30.BobbinRelayRailTwentyThreeParallelFieldPrimeCarryRelaySetup

/-!
A same-time strobe and operand on the five-state score marker.
On four pulses per unit and one optional pulse, a 559-ray crossing
produces the six-tick rotation of the Crystal clock. The first break
is at a common phase, independent of the extra pulse.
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

def panel : Nat := 0x7a1603173c90e028acb811a5044a94edf083210a4431c50d72ca34923c56a65a45ca6468c7d0133ba9d4563c4193327f9ace56c13418a8c2ea3e28f8ba8f8bc62ea3e2f18ba8
def cycle48 := digits "200212221212222021212212122121221202021222201221"
def gap (b : Bool) := digits (if b then "12121212" else "02122120")
def tail (b : Bool) := cycle48.take 41++gap b
def incoming (b : Bool) := (stack b.toNat).reverse++prolonged true
def prefixAt (i : Nat) := Crystal.film cycle48.reverse (i+8) (cycle48.take 41)
def watch (x : Tape) (n i : Nat) (b : Bool) := Future x n (prefixAt i++gap b)

def Works (b : Bool) := ∀i,
    Crystal.Piece (Crystal.film (stack 4) i (incoming b))
      (Crystal.film cycle48.reverse (i+8) (tail b)) 559 panel

theorem transmit (hn : 2≤n) (h : Distance x n (4*i+b.toNat))
    (p : Mark (steps x (12*(4*i+b.toNat))) n (prolonged true))
    (d : Window x n 559 panel.testBit) (ok : Works b) :
    watch x (n+559) i b := by
  have e := h.future.join (b:=prolonged true) (by
    rw [List.length_reverse,stack,train_size]
    exact p.future)
  have c : Crystal.film (stack 4) i (incoming b)=
      (stack (4*i+b.toNat)).reverse++prolonged true := by
    rw [Crystal.film,←Crystal.groups,incoming,stack,stack,stack,
        Nat.add_comm (4*i),append_train,List.reverse_append,List.append_assoc]
  rw [←c] at e
  have l := ok i hn e d
  rwa [watch,prefixAt,Crystal.film,List.append_assoc]

end Field.Pair.Prime.SixPulse.Command.Release

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
