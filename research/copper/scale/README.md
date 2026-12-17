# A stationary counter comparison on every compiled Mirror input

Two nonnegative integers X and Y go directly through the standard
[Script compiler](../../../Rule30/DoubleRelayBobbinTrackLatchScript.lean).
The [Mirror program](../../../Rule30/DoubleRelayBobbinTrackMirrorCounter.lean)
alternates decrements and then either halts or increments Y forever.

One [fixed encoding](../../../Rule30/CopperScaleSocket.lean) works for all X
and Y, including equal counters. Feed it only the compiled cyclic-tag
tape. Both periodic backgrounds are fixed. A single comparison between
the current Rule 30 bit at site 0 and that bit thirteen ticks ago
suffices to detect eventual halting. Alternatively wait for `01` at
sites 0 and 1.

| Counter relation | First mismatch at site 0 | First stationary `01` | Terminal 40-command cycle |
|---|---|---|---|
| X ≤ Y | 259T + 332 | 259T + 331 | Reached |
| Y < X | Never | Never | Never reached |

T is the prepared physical contact time. No detector needs its value.
All times in the table are Rule 30 ticks, except the cycle length,
which counts cyclic-tag commands.

## How length chooses the arrangement

[Verse](../verse/README.md) supplies the phase-five projection and the
contact calibration for two orders of an unequal pair.
[The width identity](../../../Rule30/CopperScaleLength.lean) now determines those
orders from a single integer. Let F be the compiled length of the (0, 0)
tape, and C twice the bit count of an extra compiled X letter. For the
actual cyclic-tag tape length L,

```text
(L − F) / C + 2 = 2^X + 2^Y.
```

Two set bits give the positions of the smaller and larger exponent.
One set bit at j means both exponents are j−1. The geometry therefore
uses an unordered pair and is identical for the two counter orders.
The installer constructs both reference tapes from the width and
calibrates with both initial binary ages. When the ages coincide,
[the zero-width bisection](../../../Rule30/CopperScaleSocket.lean) stays at the
initial high sample.

This uses substantial information specific to the compiler. At each
width there are only one or two possible Mirror tapes. On equal inputs
the width already identifies the unique positive answer. On unequal
inputs it leaves the order undetermined. Both physical runs agree
through tick T+1 at every site at or west of 41.

## Which bit travels?

The first seek sweep distinguishes the held Y shadow from the held X
shadow at the first record following the shared X prefix. The same test
works [even on ties](../../../Rule30/CopperScaleTie.lean), including (0, 0).
Its phase-five head controls the long write of this very interpreter.
Every command up to this point exposes a genuine raw head. The moving
parse and next duration remain unique indefinitely.

[The route proof](../../../Rule30/CopperScaleRoute.lean) verifies the rank to
receiver contact and separate diagnostic interventions on its two ends.
The unmodified evolution supplies the actual verdict. Contact occurs
later than the selected launch. It need not occur during that command.

[The main theorems](../../../Rule30/CopperScaleResult.lean) are `reports`,
`recurrence` and `periodic`. The stationary verdict is equivalent
both to Mirror halting and to eventual recurrence of the literal
40-command terminal state and its three-high signature.

The station relays one prepared decision from the initial seek. It
does not directly observe a stream of recurring triples. The family
uses a single interpreted program and the initial-length identity.
Handling arbitrary interpreted programs and an unknown first halt
time remains open.

```sh
lake build Rule30.CopperScaleResult
python3 -m unittest discover -s tests -p test_copper_scale.py -v
```

[Independent tests](../../../tests/python/copper/test_copper_scale.py) read the exact packed
layout on a counter grid and on inputs up to 129. Short Rule 30 rank
replays test calibration, including zero and both signs of the age
difference. Full compiled Rule 30 spacetime diagrams remain out of
numerical reach.
