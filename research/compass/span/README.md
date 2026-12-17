# Reading the tape at a halt

[Queue](../../compass_queue/overview/README.md) and [Ring](../ring/README.md) both encode the
complete current tape and phase in the width of the moving row. Given
a genuine marked launch, **one measurement suffices for the output**.
Even one whole instruction later, the marked operation can be undone.
No earlier tape is needed.

The open problem is recognizing the right instant. At other times,
the same measurement can produce a plausible tape unrelated to this
execution. The proof does not identify a pattern whose unrestricted
occurrence signals a halt.

## What to measure

At tick t, ray r means physical site t+r. Locate the leftmost one
on the row and call its ray L. Measure W = −2 − L. A known blank
exterior lets us start the search anywhere on the left beyond the
finite patch, with an extra two rays per elapsed tick. Padding the
search interval with additional zeros has no effect.

Take the integer part of W/(2P), where P is the strobe period.
Write this number as an odd number times a power of two. Call the
exponent k. Subtract one from the odd number to get the body B.

| Measurement | Queue | Ring |
| --- | --- | --- |
| Period P | 16 times the header period | 32 |
| Phase | k/3 modulo the program size | k/4 modulo 3 |
| Empty body | 0 | 12 |
| First bit of a nonempty body | 1 if B mod 8 is 6, else 0 | 1 if B mod 13 is 9, else 0 |
| Body after removing that bit | floor(B/8) | floor(B/16) |

Repeat the last two operations until empty. In Ring, each hexadecimal
digit depends on the next symbol. The residue modulo 13 cancels that
dependence. The decoder works throughout ticks 0 through P−1 after a
launch. During this interval W increases by two per tick, leaving the
quotient unchanged.

If the source instruction was marked, it consumed a one and appended
the known entry for the marked phase. Given the **next** launch,
remove that many trailing symbols, then prepend one. This includes
empty appendants. Ordinary empty-tape halting offers no such guarantee
about the consumed bit. When every entry is empty, both single-bit
inputs lead to the same empty launch.

## Determining the next observation

A separate observer uses the low power of two in the quotient
and the largest power of two **strictly below** W, called C. It
reads the physical pop taps without traversing the rest of the tape.
C is unchanged on removal of the first symbol.

* In Queue, the current header supplies the table. Read tap k+1
  after P times 2^k ticks. If needed, sample tap k+2 at three times
  that delay. The selected entry m is zero on a zero head. After the
  pop the extension takes 2Cm ordinary ticks.
* In Ring, sites 2 and 142 give emptiness and the head. Up to two
  samples give the pop delay. The three physical lines at 69, 85 and
  119 choose the entry. After the pop, site 2 selects the fresh or
  surviving case. For a nonempty appendant the extension takes
  C/128 times the count from [Shuttle](../shuttle/README.md), using
  eight times the fresh count or the unscaled reverse count.

Each extension can equivalently be measured by the first arrival at
one selected station. Queue looks for a one, Ring for a mismatch
between two sites 143 cells apart. The observer chooses that station.
The normalized width can encode an arbitrarily long word, so computing
with it can give the observer substantial power.

The launch rule repeats until emptiness, with no source step count
supplied. The proof relates every selected time to the corresponding
source state. All cells evolve by ordinary Rule 30. This still leaves
an unbounded external calculation between observations.

## Replay and proofs

```sh
make orbit_fast
python3 -m research compass_span queue 0 10 --steps 4
python3 -m research compass_span ring 0,, 10 --steps 2
python3 -m unittest discover -s tests -p 'test_compass_span.py'
lake build Rule30.CompassSpanOutput
```

With input `10` and appendant `0` the first step leaves `00` in both
layouts. Queue reaches this tape at tick 16,448, Ring at 1,557,536.
Queue then reads the surviving zero and the appended zero, reaching
empty at tick 30,272. These are finite replays. The script measures
the initial width once, uses the edge speed for later widths, checks
the raw probes with a separate runner and compares events with the
source program.

[Measurement](../../../Rule30/CompassSpanMeasure.lean) ·
[Return stations](../../../Rule30/CompassSpanStation.lean) ·
[Iteration](../../../Rule30/CompassSpanProgram.lean) ·
[Queue](../../../Rule30/CompassSpanBinary.lean) ·
[Ring](../../../Rule30/CompassSpanHex.lean) ·
[Tape decoder](../../../Rule30/CompassSpanTape.lean) ·
[Marked predecessor](../../../Rule30/CompassSpanOutput.lean)
