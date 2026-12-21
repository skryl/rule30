# A moving two-bit register with a generated sign command

A computed bit c chooses between m and −m modulo four. The
operand m is supplied independently. It can be any of 0, 1, 2 or 3.
The two bits of m have disjoint sets of input cells. The command
c can come from a [moving oscillator and word scan](MAJORITY_WORD.md)
followed by any finite serial arithmetic program.

The register has two ways to continue.

* On one periodic western background it increments every 13 ticks
  **forever** while moving nine sites west. Each newly reached
  station sees the two current digits, XNOR, NAND, OR and implication.
  A computed bit at that station feeds the next update.
* On an alternating western background it takes a prescribed
  number of steps. The high digit feeds another arithmetic program
  and a [fixed all-time detector](../lamp_stop/DOCK.md).

All ordinary operations are on one Rule 30 orbit. The two modes
use different initial stock. The perpetual register has four
states. It does not store an unbounded count.

## The live sign command

Write m = a + 2b. At entry the cells at p and p+1 are 0 and c. In
the direct installation c is one input site. The following mask,
read at sites p−1, p−2, … in increasing bit order, supplies the
operand. The two groups of changing cells have sizes seven and five.

~~~text
0x2541a3ff XOR (a · 0x2250d0) XOR (b · 0x212c)
~~~

The remaining stock is identical for all eight direct inputs,
including the infinite motion. For a generated command, the mask
describes the operand strip at entry. A preceding program can
change the encoding of those bits on the original row.

At tick 15 the six cells beginning at p−15 suffice for the
operation. Only the fifth depends on c. West is on the left.

| m | Activation word | Result for c = 0 | Result for c = 1 |
| --- | --- | --- | --- |
| 0 | 0000c1 | 0 | 0 |
| 1 | 0111c1 | 3 | 1 |
| 2 | 0011c1 | 2 | 2 |
| 3 | 0110c1 | 1 | 3 |

At tick 21 the result begins at p−21. Its low digit is a. Its high
digit is b XOR (a AND NOT c). A diagnostic change of only site
p−11 at tick 15 reverses the high output exactly for odd operands.
The rest of the input tape is unchanged.

For example, a signed addition and subtraction on input 11 gives
zero and c = 0. On 10 it gives one and c = 1. With operand 1 and
no further increments, the first run produces 3 and the second
produces 1. Their high digits give a report at tick 42455 and
permanent silence respectively. In the two separate diagnostic
runs changing the computed c at activation exchanges these outcomes.

## Thirteen ticks of motion

The register code for low and high digits u and v is

~~~text
0 u 1 u u 0 v
~~~

Let this code begin at site L. The western input on the two
diagonals through L−2 and L−1 is given in pairs. Write each
pair as its western bit plus twice its eastern bit. After seven
ticks of the word `3223213`, the cells starting at L−7 are

~~~text
0 0 1 1   0 (NOT u) NAND(u,v) u v XNOR(u,v)
~~~

The first four sites supply two consecutive pairs 11 to the rest.
Four more 11 pairs finish the operation. The new seven-cell register
starts at L−9. Its digits are NOT u and v XOR u. The continuation
now comes from a position four rays farther east.

The generated v at L+1 at tick 7 has a specific role. Replacing
it alone by z gives high digit NOT v if u is one, and z if u is
zero. Thus changing one generated site affects the next high
digit exactly for u = 0. On that branch **all** subsequent high
digits remain different. This diagnostic can be made after
arbitrarily many completed operations.

## What the fixed station receives

For step k, put T = 21 + 13k and L = p − 21 − 9k in the direct
installation. The physical site L+1 has the following readings
starting at T. The input register for this step is the earlier
sign result plus k, reduced modulo four.

| Delay | Cell |
| --- | --- |
| 0 | u |
| 1 | 1 |
| 2 | u |
| 3 | NOT u |
| 4 | 0 |
| 5 | XNOR(u,v) |
| 6 | 1 |
| 7 | v |
| 8 | NAND(u,v) |
| 9 | u OR v |
| 10 | v implies u |

The Lean proof constructs a recurring diagonal supply by taking
longer finite prefixes. Every step fixes at least one more pair.
The translated western half-line returns after each operation.
Left permutivity then implies an eventually periodic western
background by the [spatial closing theorem](../../../Rule30/PacketSpatial.lean).
All cells to the east of p+1 are initially zero.

Choosing p = 20 + 9k makes the receiving site zero. The theorem
`Station.appointments` takes k through multiples of one positive
period so even the phase of the western background stays fixed.
These are late appointments across a family of orbits. An
individual register passes each station once.

The accelerated replay reconstructed a 2695-cell western prefix
and period 23785. It compared the returning interval through a
whole extra period. For m = 3 and c = 1 it observed `01010110101`
at site zero from tick 309226, at k = 23785. The general Lean
period proof is independent of these measured constants.

## Exit to the detector

An eleven-pair exit word `32202320103` leaves a common eight-cell
prefix. The four following arrivals return the high bit alone to
a serial input with any requested continuation. Starting at the
sign command, the total duration is 36 + 13k and the westward
distance is 28 + 9k. The output is bit one of the signed result
plus k. At fixed k, changing the single activation cell still
reverses this bit exactly for odd m.

The detector theorem quantifies over every tick, including before
the launch and after a negative result. Its deadline is fixed by
the supplied program. In the perpetual mode a scheduled reading
of the moving register is an external observation. That mode has
no intrinsic halt test here. The sign command consumes its choice
bit and acts on a fresh two-bit operand. It does not implement the
[conditional switch](../complexity/SWITCH.md) that must preserve
an arbitrarily large counter.

## Verification

~~~sh
make orbit_fast
python -m research.general.grid_revisit.grid_revisit_majority_turn 1 3 23785 --perpetual
python -m research.general.grid_revisit.grid_revisit_majority_turn 11 1 0 --program AS
python -m research.general.grid_revisit.grid_revisit_majority_turn 10 1 0 --program AS --flip
RULE30_SHIFT_DOCK=1 RULE30_TURN_FULL=1 python -m unittest discover -s tests/python/general -p test_grid_revisit_majority_turn.py
~~~

* [One step](../../../Rule30/GridRevisitMajorityHigherShiftStoreTurn.lean),
  [recurrence](../../../Rule30/GridRevisitMajorityHigherShiftStoreTurnLoop.lean)
  and [stationary operations](../../../Rule30/GridRevisitMajorityHigherShiftStoreTurnWatch.lean)
* [Command](../../../Rule30/GridRevisitMajorityHigherShiftStoreTurnChoice.lean),
  [independent input fields](../../../Rule30/GridRevisitMajorityHigherShiftStoreTurnLoad.lean)
  and [site zero](../../../Rule30/GridRevisitMajorityHigherShiftStoreTurnStation.lean)
* [High-digit exit](../../../Rule30/GridRevisitMajorityHigherShiftStoreTurnExit.lean)
  and [oscillator and detector](../../../Rule30/GridRevisitMajorityHigherShiftStoreTurnBeacon.lean)
