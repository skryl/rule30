# A stationary alarm for two unbounded Bobbin input words

A single Rule 30 detector decides exhaustion on a restricted family of
Bobbin tapes of arbitrary length. Both input words can vary freely. Every
letter selects one of two physical instructions. Their durations agree,
and the separator and final release each use a fixed instruction.
The compiler never needs to evaluate the exhaustion predicate.

This result implements a **finite-state reduction**. The program grows
with the input. The live register has sixteen states. This gives neither
unbounded storage nor a universal interpreter.

## Source and detector

Bobbin has records `X = 01000` and `Y = 00100`. For any two finite
binary words `u` and `v`, make the tape

```text
L(u) XXXYXX L(v) XXXX 0
L(0) = XXXXX
L(1) = XYXXXX
```

The trailing zero is one literal cell. The row encoding has a common
period-101 western exterior and a zero eastern exterior. For
`n = |u| + |v|`, the Lean theorems
[`live`, `intrinsic` and `detected`](../../../Rule30/HiddenTileHollyApexResiduePeriod.lean)
prove the following claims.

* Site +245 at tick `40099n + 79637` is high exactly when the source
  eventually empties.
* The alarm occurs at a tick `t` exactly when the source eventually
  empties **and** `t = 40099n + 82315`.
* Consequently, even an observer with no knowledge of the length can
  recognize exhaustion by waiting for that fixed alarm at site −884.

The timestamp is the beginning of a window. At the one sensor, look for
`0111001`, then highs at the 42 predetermined [Beacon offsets](../../../Rule30/TagRelayApexBeaconLongWord.lean)
`probe 0` through `probe 41`, plus at least one high at offsets
38111 through 38117 inclusive. This uses 56 samples and can be confirmed
38117 ticks after the window starts. A seven-tick match alone has false
positives. The [all-ticks proof](../../../Rule30/HiddenTileHollyApexResidueAlarm.lean)
uses the next launch's guaranteed low interval to reject every
intermediate phase-five read, including the initial phase. At the terminal
read these seven late samples lie in periodic stock, which always supplies
a high.

## Why sixteen states suffice

[Two sweeps of the actual source](../../../Rule30/HiddenTileHollyApexResidueSource.lean)
give a FIFO of positions of high cells. Every input one contributes a 3,
the separator contributes a 0, and the write phase is zero. A third sweep
leaves only one entry `a`, with write phase `a+b mod 5`, where `a`
and `b` count ones modulo five in the first and second words. Lean
proves the following table including the non-exhausting cases by a
preserved nonempty class or a periodic orbit.

| a \\ b | 0 | 1 | 2 | 3 | 4 |
|---|---|---|---|---|---|
| 0 | 0 | 1 | 1 | 1 | 0 |
| 1 | 1 | 0 | 1 | 0 | 0 |
| 2 | 1 | 0 | 0 | 0 | 0 |
| 3 | 1 | 1 | 1 | 1 | 1 |
| 4 | 0 | 1 | 0 | 0 | 0 |

Here 1 means eventual exhaustion. Read a row cyclically from column
`b`. The resulting five bits predict exhaustion after appending
zero through four further ones. There are exactly sixteen distinct
continuations. [The stationary machine](../../../Rule30/HiddenTileHollyApexResidueMachine.lean)
uses a physical phase for each one. Theorems `full` and `distinct`
show that every phase is used and that different phases can be separated
by further input. A deterministic one-pass machine reading these letters
must distinguish those sixteen possibilities.

## Physical release

The register returns to site zero after 40099 ticks per letter and 40100
for the separator. The [release instruction](../../../Rule30/HiddenTileHollyApexResidueTerminal.lean)
converts every phase to a traveling packet, executes one common control,
and reaches a receiver with a shared ten-cell context 493 at sites
+235 through +244. Only the eleventh receiver bit at +245 carries
the decision. In 569 ticks it selects stationary phase 5 or 1.
The [sixteen checked arrival paths](../../../Rule30/HiddenTileHollyApexResidueCode.lean)
cover every possible incoming phase.

The ordinary orbit needs no edits. A separate diagnostic sets the
decision cell to an arbitrary chosen bit. Lean proves that all windows
starting from the receiver's return onward then report precisely that
bit. This distinguishes a causal input to the receiver from a correlated
measurement.

## Replay

```sh
python -m research hidden_tile_holly_apex_residue 1 11
python -m research hidden_tile_holly_apex_residue 1 01
APEX_RESIDUE_FULL=1 python -m unittest discover -s tests -p test_hidden_tile_holly_apex_residue.py
```

For `1,11` the pin is high at tick 199934 and the only alarm starts
at 202612. For `1,01` the pin is low and the detector stays silent.
The Python replay computes only the required causal interval and
samples the entire detector column through the final window. Passing
`--toggle` requests the separate intervention. The infinite-time
exclusion and fixed exteriors come from the Lean proof.

Individual binary letters are independent choices of **control
instructions**. Their compiled western regions can overlap. The
[six-record raw pin circuit](../holly_apex_sextet_pin/README.md)
uses independently editable initial sites instead. A generalization
would admit unboundedly many such raw sites or feed a growing queue
into this same release without classifying the input in advance.
