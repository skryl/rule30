# Two physical carries after the first substitution

[Observation theorem](../../../Rule30/TrackSpoolQuadHistoryRun.lean) ·
[Fixed universal source](../../../Rule30/TrackSpoolQuadFixed.lean) ·
[Single-cell intervention](../../../Rule30/TrackSpoolQuadCutRun.lean) ·
[Replay](quad.py)

For every nonempty even payload P and every literal input, the
[Switch construction](switch.md) reaches the first selection across
generated records. A four-state physical scan now carries out **one
more selection on the resulting word**. Both nested selections have
a causal diagnostic. Removing just one high from an occupied
singleton script reverses the phase read at the next X. This works
at either of two successive generations and at any eligible lane,
including when many other lanes remain between it and the reader.

This is still a finite observation of a Rule 30 trajectory. The
external observer chooses script masks using two physical bits,
samples predetermined sites, and omits vacant slots. It has no
autonomous halt signal. Applying the result to the
[fixed universal payload](../../../Rule30/DoubleRelayBobbinTrackFixed.lean)
does not prove universality of Rule 30.

## A selection across a selection

Write the nonempty input length as 2^h × (2t+1). Use the same
initial thinnings as in Switch. Let p be t modulo 2. The m =
floor((t+1)/2) selected input bits have indices 2^h × (4j+2).
At turn h+2 their records form E. Each selected zero writes a
singleton zero and each selected one writes P.

A walk with phase f and initial bit a keeps the symbols at indices
a, a+2, a+4, and so on. If f is one, it also substitutes the kept
symbols according to the same zero or P rule. The scanning bit
toggles once per input symbol, including those it skips.

| Turn | Word | Initial bit | Physical date for each X or Y |
| --- | --- | --- | --- |
| 0 through h+1 | Original bits at the prescribed stride | 0, then 1 at h+1 | T |
| h+2 | E | p | T |
| h+3 | F from walking E with phase p | f | T−5 |
| h+4 | G from walking F with phase f | g | T−6 |

Dates use a **different return T for each pass**. All observations
increase strictly. `Quad.History.actual` proves the entire X and Y
configurations, phases and tapes, at pass numbers 0 through 2h+9.
The empty input remains empty. `Quad.actual` uses the same board
with another schedule, reading literal pins at T−2 and both later
turns at T−6. `Quad.Universal.finite` specializes that schedule to
the fixed two-counter compiler.

### Why four states suffice

Use two bits a and d in each incoming carry q = a + 2d. Both start
at p. For a selected bit b let B be that lane's piece of F.

* If b is zero, B is a singleton zero when a is zero and empty
  otherwise. Increase q by 1 modulo 4.
* If b is one, B is the walk on P with phase p and initial bit a.
  Keep a and complement d exactly when B has odd length.

The first scan finishes with low bit f. At each lane the second
scan starts its walk on B with the bit f XOR a XOR d. To verify
this, observe that a XOR d starts at zero and changes precisely
when B has odd length. On the final lane a has become f, so the
second terminal phase g is exactly the final d. The two parities
needed when b is one are constants of P and p. Neither one
requires a scan over the input.

With P = 1001, inputs 111111111 and 110111011 give the same f = 0
and different g. Two selected zeros restore the first parity but
leave one singleton in F, reversing the second parity.

[Walk proof](../../../Rule30/TrackSpoolQuadState.lean) ·
[Later masks](../../../Rule30/TrackSpoolQuadLate.lean)

## The row and the six-layer transfer

All strings run from east to west. The two infinite exteriors
have the same period-five background as Switch. The patch starts
at z with an eight-site lead, then the selected input bits as
lanes, then the original word as reserve lanes with fixed ones in
the positions already moved. The final 41 sites are a terminal
word. The layout depends on the length and P. One input literal
has a dedicated lane with repeated copies and complements. No
initial site stores a scan of earlier literal values.

For N = length(P) and n = length(input), the advertised bounds
are deliberately loose.

```text
C = (8N + 12)(N + 1)^3
r = 8C
pitch = 304r + 76
W = 49 + pitch × (n + m)
T(i) = 30 × 2^(W + i)
```

A literal lane uses r copies of a neutral 304-site tile. The tile
contains four identical pairs of 38-site tokens Y(b), Y(1−b).
Here Y(b) names a physical token, separate from a cyclic-tag Y
script.

```text
Y(b) = 001100011000001111110 b 1100110000000011
```

At T−6, the column of six inverse carry states can have the
following four values at a token boundary. Digits 0, 1, 2
denote cold, warm, hot in the
[local scan table](../../../Rule30/RingScan.lean).

| q | Column | Y(0) sends it to | Y(1) sends it to |
| --- | --- | --- | --- |
| 0 | 002212 | 1 | 0 |
| 1 | 120022 | 2 | 1 |
| 2 | 002210 | 3 | 2 |
| 3 | 120021 | 0 | 3 |

Thus each pair rotates once and each tile is neutral. A separate
76-site tail advances the scan only once on each selected lane.
Its first token is Y(b). Its other token implements an identity
or a swap of the high bit separately for each low bit. The
respective 38-site words are listed in
[QuadGate](../../../Rule30/TrackSpoolQuadGate.lean). Reserve tails
undo any first-token rotation. The kernel verifies each transfer.

[Frame](../../../Rule30/TrackSpoolQuadFrame.lean) ·
[Site and exterior proofs](../../../Rule30/TrackSpoolQuadBoard.lean) ·
[Pitch and capacity](../../../Rule30/TrackSpoolQuadWindow.lean)

### Raw sites

Count offsets from zero toward the west. In the first token of
a pair, the following sites are high under the given conditions.
The carry in this table means the incoming carry **of that pair**.

| Date | Offset | High when |
| --- | --- | --- |
| T | 21 | b = 1 |
| T−5 | 24 | a = 0 and b = 0 |
| T−5 | 33 | a = 0 and b = 1 |
| T−6 | 29 | q = 3 and b = 0 |
| T−6 | 35 | q = 0 and b = 1 |

The second token at T provides the complement. Rotating to the
next pair at T−5 gives the missing odd selection. At T−6, to get
the product of original incoming state q and literal value c,
use pair (3+c−q) modulo 4 and choose offset 29 or 35 according
to c. Distinct masks use separate tile copies. Dedicated low
sites fill zeros. The terminal Y(1) followed by 111 carries f
at offset 6 at T−5 and offsets 40 and 12 carry f and g at T−6.

[Physical pins](../../../Rule30/TrackSpoolQuadPins.lean) ·
[Additional dates](../../../Rule30/TrackSpoolQuadHistory.lean) ·
[Script assembly](../../../Rule30/TrackSpoolQuadHistoryRead.lean)

## Causal diagnostic

The Y script of a singleton zero has a single high at index 2.
In the trajectory with the three return offsets, pick either of
these two generations.

| Delete one high | Eligible selected lane | Tile and offset inside tile | Next phase |
| --- | --- | --- | --- |
| Y(h+2) at T | b = 0 | 2 and 59 | f reverses |
| Y(h+3) at T−5 | b = 0 and incoming a = 0 | 8 and 24 | g reverses |

These are **separate interventions**. After a single edit,
ordinary Rule 30 resumes. Changing one physical high suffices
even though other copies of the literal remain unchanged. The
proof transports the change through every remaining tile, tail,
reserve and the terminal. It does not claim that the edited tape
is another valid program execution.

[Local intervention](../../../Rule30/TrackSpoolQuadCutGate.lean) ·
[Transmission](../../../Rule30/TrackSpoolQuadCutLine.lean) ·
[Orbit proof](../../../Rule30/TrackSpoolQuadCutOrbit.lean)

## Replay

```sh
lake build Rule30.TrackSpoolQuadFixed Rule30.TrackSpoolQuadCutRun
python3 -m research.track.spool.quad 101100 110111011101111 --cuts
python3 -m unittest tests.python.track.test_track_spool_quad
```

The replay uses exact inverse transfers on each distinct tile and
checks neutrality before compressing its repetitions. A literal
cyclic-tag interpreter then checks every observed tape and phase.
The tests also scan complete shorter ribbons retaining all the
diagnostic pins. The exponential return times and large site
bounds preclude practical execution of the fixed universal word.

[Python replay](quad.py) ·
[Tests](../../../tests/python/track/test_track_spool_quad.py)
