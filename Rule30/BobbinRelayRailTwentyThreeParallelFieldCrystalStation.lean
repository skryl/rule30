import Rule30.BobbinRelayRailTwentyThreeParallelFieldCrystalStock

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
Twelve cells cost 648 ticks and 984 rays. Spending seven
48-tick delays exactly cancels the remaining displacement. All
samples are therefore at a single physical site, without routing
or observer feedback.
-/

namespace Field.Crystal
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s : Tape} {n i k t r l m w j : Nat} {u v z a b : Trace}
variable {b : Bool}

theorem raw (hn : 2≤n) (h : source x n i b) (d : drop x n=load stock)
    (k : Nat) (l : r≤i) :
    steps x (539+54*k+48*r) (n+716+82*k)=(!b || decide (r<i)) := by
  have e := report (by omega) (perpetual hn h d k).1 l
  rw [←steps_add,show n+717+82*k-1=n+716+82*k by omega,
    show 444+54*k+(48*r+95)=539+54*k+48*r by omega] at e
  exact e

theorem sample (hn : 2≤n) (h : source x n i b) (d : drop x n=load stock)
    (l : 7*j≤i) :
    steps x (539+984*j) (n+716+984*j)=(!b || decide (7*j<i)) := by
  have e := raw hn h d (12*j) l
  rw [show 539+54*(12*j)+48*(7*j)=539+984*j by omega,
    show 82*(12*j)=984*j by omega] at e
  exact e

theorem stationary (hn : 2≤n) (h : source x n (7*m) b) (d : drop x n=load stock)
    (l : j≤m) :
    steps x (539+984*j) (n+716+984*j)=(!b || decide (j<m)) := by
  have e := sample (j:=j) hn h d (by omega)
  simpa only [show 7*j<7*m ↔ j<m by omega] using e

theorem physical (hn : 2≤n) (h : source x n (7*m) b) (d : drop x n=load stock)
    (l : j≤m) :
    Rule30.run (RingScan.row x) (539+984*j) (-↑(n+177 : Nat))=(!b || decide (j<m)) := by
  have e := congrFun (run_eq x (539+984*j)) (n+716+984*j)
  rw [stationary hn h d l] at e
  simpa only [atTime,Cascade.frame,Int.zero_add,
    show (↑(539+984*j : Nat):Int)-↑(n+716+984*j : Nat)= -↑(n+177 : Nat) by omega] using e

end Field.Crystal

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
