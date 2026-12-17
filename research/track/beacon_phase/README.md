# A periodic gate still accepts the wrong eight-phase input

The exact singleton and five-low warnings on
[Beacon](../beacon_limit/README.md) use a running command reader.
Can gate phase and the input length take its place? Even a much
stronger test fails on a **single four-instruction program** of the
fixed Script interpreter.

The program in [Length](../../../Rule30/TrackBeaconLength.lean) enters label 0.

| Label | Instruction | Positive target | Zero target |
| --- | --- | --- | --- |
| 0 | Decrement Y when possible | 1 | 2 |
| 1 | Decrement X when possible | 0 | 3 |
| 2 | Increment Y and stay at 2 | | |
| 3 | Halt | | |

It halts exactly when X < Y. [Script.fixed](../../../Rule30/DoubleRelayBobbinScriptSource.lean)
transfers this statement to the fixed eight-rule cyclic tag table.
[Deck.notice](../../../Rule30/TrackBeaconDeck.lean) also gives the same
positive test at any of the three singleton stages on Script.

## Information available to the test

Fix any positive period m, any prefix length k, any finite automaton
on bits and any moving-coordinate cutoff b. The test may use all of
the following.

* The exact length and first k bits of the initial **raw CTS tape**.
* The final state of the automaton on that tape for **every** start
  state, so arbitrary regular checks are available.
* All three entire infinite movies, starting at tick zero, of every
  moving site at or east of b. These come from Beacon, the ordinary
  Queue encoding and [Span](../span/README.md) on that same input.
* At a candidate report tick t, the phase t modulo m and the entire
  moving row on one of the three preparations, identified to the test.
  In particular it can ask about the entire future from that row.

A report means that the test succeeds at some tick on some preparation.
The predicate can ignore any inputs and can insist on any one preparation.
The phases of the physical Rule 30 ticks here are distinct from the eight
rule indices of the cyclic tag commands.

[Drive.noPeriodic](../../../Rule30/TrackBeaconPeriodic.lean) proves that no
such test recognizes halting. In fact, for any choice of b, k, m and
automaton, [Drive.allThree](../../../Rule30/TrackBeaconFamily.lean) supplies
two counters k < x < y **before the test predicate is chosen**.
The loop input (y,x) and halt input (x,y) agree on all the initial
information, including the entire eastern movies. On each preparation
the loop run reaches the exact full initial row of the halt run at
some offset D divisible by m. A hit at t on the halt run is a hit
at D+t on the loop. The offset can differ between preparations.

This result leaves open a stationary laboratory detector. A fixed
site j reads moving site j−t, eventually west of every fixed cutoff.
The result also leaves open synchronized observations of multiple
full rows, an evolving reader retaining the command origin, and
different physical preparations.

## Why a single swapped pair works

1. The Script compiler emits the same bank of X and Y tokens twice.
   [Deck.shape](../../../Rule30/TrackBeaconDeck.lean) factors the raw tape
   as A, bank, B, bank, C with fixed surrounding words. Each bank
   is X repeated 2ˣ−1 times followed by Y repeated 2ʸ−1 times.
   Both tokens have the same positive width, so swapping preserves
   total length and any prescribed prefix once x and y are large.
2. [Transport](../../../Rule30/TrackBeaconTransport.lean) expresses each
   physical installation time as a fixed offset plus a constant
   times a positional value. Beacon and Queue use base eight and
   Span uses base two. The X and Y frames shift the same payload
   by seven and ten padding bits respectively before Weave coding.
   Moving a zero across a bit never decreases the value when it
   puts that bit later. [Order](../../../Rule30/TrackBeaconOrder.lean)
   proves this for each of the three digit maps. Thus the loop
   row is always the earlier or equal one.
3. Modulo any positive M a word acts on suffix values by a finite
   affine transformation. Take M separately on each preparation as
   m times a return period of the region at or east of b. Combine
   the three affine transformations with the full state transition
   function of the chosen automaton.
   [Digest](../../../Rule30/TrackBeaconDigest.lean) and
   [Automaton](../../../Rule30/TrackBeaconAutomaton.lean) show that a common
   pair x,y can give equal transformations of both repeated tokens.
   This uses eventual periodicity twice, first for token repetition,
   then for powers of two modulo the resulting period.
4. The dates agree modulo M, and each installation is on its
   preparation's common orbit. This gives an exact whole-row
   advance by D and equality from the start of every moving site
   above the cutoff. Those sites evolve independently of the rest.

[Replayable.shadow](../../../Rule30/TrackBeaconPhase.lean) gives a related
obstruction on the fixed Twin interpreter, again for Beacon, Queue
and Span. Its two instances differ only in the first source counter.
There the age offset exceeds any prescribed threshold and the test
has access to the movie and gate. The same-length assertion is
specific to the Script proof.

## Replay

Run `python -m research track_beacon_phase` and
`python -m unittest discover -s tests -p test_track_beacon_phase.py`.
The swapped inputs (30,6) and (6,30) have raw CTS length
221365452069591646208. Modulo 29 × 2¹⁸, the Beacon installation age
is 1688723 on both, and the positional values before the common
offset and scale are 936230 on Queue and 2425088 on Span. The
checksum obtained by weighting bit i by 5ⁱ modulo 17 is 3 on each.
The swap (6,7) changes Beacon phase modulo 29.

The calculation uses the full 12885098496-bit Script payload by
summing its strided runs in modular arithmetic, and concatenation
DAGs for the input tapes. A small literal alphabet checks the same
arithmetic against materialized bits. The replay directly evolves
the Beacon reference for the reduced residue on the moving strip
from −44 to 0. The infinite movies and whole-row coincidences follow
from the proofs.
