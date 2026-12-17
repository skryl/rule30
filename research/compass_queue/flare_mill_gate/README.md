# Two marks and a stationary Rule 30 decision

A fixed three-cell patch on the period-143 background reads two
independently editable operands. One cell at tick 15 holds the
complemented answer. A change at that one evolved cell exchanges a
permanently quiet clock and a first `00` at site 2. The clock can run
for arbitrarily long on the same periodic orbit before the two input
cells are set.

This decides empty versus productive for a restricted cyclic-tag
language with two separated marks. The source positions are brought
together by the encoding. There is no requirement that their physical
spacing match their queue spacing. The detector computes the halting
predicate here. Its time does **not** track individual queue commands.

## Source family

Use [Mill](../flare_mill/README.md)'s appendants
`(000, 0, 0111, ε, 10)` at phase zero. Put `V = 00111` and take

```
0111 a0111 V^(m+1) b0111
```

for arbitrary bits a, b and m ≥ 0. The length is 19+5m.
Both operands low gives the productive rotation. Either single
mark gives an empty queue. Two high marks produce a new behavior.

| m modulo 5 | Both marks high | Empty predicate over all four inputs |
|---|---|---|
| 0 or 1 | Eventually periodic and nonempty | a XOR b |
| 2, 3 or 4 | Empty | a OR b |

The proof follows the double-mark queue through whole phase-zero
passes. After 5(3m+16+⌊3m/5⌋) commands its residual word is
`0^r 00000111100000`, r = 3m modulo 5. For r = 0 or 3 a nonempty
ten-command cycle is reached after 13 or 17 more commands. The other
three residuals empty within 54 commands. The source audit in Python
also runs the tag program directly until the first empty state or a
repeated nonempty configuration.

## Why the earlier first-arrival layout fails

On m = 0 or 1 modulo 5, changing b from 0 to 1 when a = 1 destroys
halting. Loading both marks at the original separate Mill positions
still gives exactly the first alarm for a alone. For m = 0 this is
tick 7475. Through this tick the entire half line at or west of site 2
is identical in the two runs.

More generally set K = 3(m+2)+7 and A = 9+286K. Once the first
activated cell is installed, even changing the eastern tail every tick
cannot alter that western history if the Rule 30 updates are respected
at sites strictly below the following boundary at tick t.

* For t ≤ 22 the boundary is A+27−t.
* After tick 22 it is A−⌊(t−22)/2⌋+5.

This obstruction concerns the first-arrival layout. The next construction
changes the initial receiver itself.

## A three-cell patch

Choose any k ≥ 0 and put A = 9+286k. The bare row is
`x(j) = Flare.bit(38+j)`. Its time period is 11. At any tick 11r
on this one orbit set the patch as follows. All three cells start high.

| m modulo 5 | A+15 | A+16 | A+17 |
|---|---:|---:|---:|
| 0 or 1 | 1−a | 1−b | 1 |
| 2, 3 or 4 | 1 | 1−b | 1−a |

Only the length selects the positions. For every input there are
at most two low writes. With r = 0 this is a finite-patch initial
encoding with two periodic tails and no later intervention.

Relative to loading, site A+11 at tick 15 is XNOR or NOR respectively.
A low there means the source empties. At tick 33 the outgoing ten-bit
profile at A is 320 in every firing case. It travels 13 sites west per
26 ticks and reaches site 9 at +33+572k. The first `00` at site 2
ends at **11r+50+572k**. This is also the first missing high against
the 11-tick clock `01111011111`. Every earlier sample agrees with
the unedited clock. Quiet cases agree with it forever.

Flip just A+11 at tick 11r+15 to exchange the firing and quiet cases.
The statement covers all eight input and placement combinations,
including the untouched orbit. Any nontrivial quiet branch closes
a stationary shield by tick +16, protecting all sites below A+10.
Every lower station is available in the initial phase again from
tick +22 and at each subsequent interval of 11 ticks. Reusing a
station this way needs fresh inputs. No automatic tag-word loader or
unbounded feedback loop is implied.

For k = 0 the operands occupy sites 24 and 25, or 26 and 25.
The common evolved decision is site 20. For example, take a = b = 1
and wait 12 periods. The m = 1 input stays quiet. A single flip at
tick 147, site 20 gives a first `00` at 182. The m = 3 input gives
that same hit without the flip.

## A separate whole-row intervention

For the XOR residues there is another patch with a stronger
counterfactual conclusion. Set B = 9+13n. Below B+6 use
`Flare.bit(47+j−B)`, then write the low bit first of the 20-bit word
`0x902 + 8(1−a) + 128b`. The standard encoding has a blank eastern
tail. The release and silence proofs allow every extension past the
20 bits.

At tick 2 site B+11 carries XNOR. Flipping just this cell gives the
**entire** tick-2 row for the other value of a with b fixed. Every
future row is therefore identical to that counterfactual run.
Unequal inputs end the first site-2 `00` at 39+26n. Equal inputs
protect the clock indefinitely.

## Verification

```sh
lake build Rule30.CompassQueueFlareMillSocketRead
python -m unittest discover -s tests -p test_compass_queue_flare_mill_gate.py
python -m research compass_queue_flare_mill_gate 1 1 1 --wait 12 --toggle
python -m research compass_queue_flare_mill_gate 3 1 1 --wait 12
python -m research compass_queue_flare_mill_gate 0 0 1 --whole --toggle
```

The Lean namespace is
`Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Mill`.
The main source and obstruction results are `Two.reduce`,
`Two.classification`, `Two.obstruction` and `Front.agree`.
The three-cell construction uses `Socket.language`, `Socket.literal`,
`Socket.Open.raw`, `Socket.Open.send`, `Socket.Open.lock`,
`Socket.Open.landed`, `Socket.Ready.next`, `Socket.returns`,
`Socket.correct` and `Socket.causal`. The whole-row variant uses
`Gate.exchanged`, `Gate.continuation`, `Gate.correct` and `Gate.causal`.
Finite tables use kernel reduction. The Python tests check exact
light cones over finite windows. Permanent quiet and unrestricted
waiting are Lean statements.
