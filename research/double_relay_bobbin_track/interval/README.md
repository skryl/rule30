# A timing-only halt test with arbitrary missing launch pulses

For the [eight-rule latch](../latch/README.md), keep
any infinite subsequence of genuine command **launch** timestamps.
In every window of 21 retained timestamps use only the first and last.
The receiver needs no command numbers or bound on the number of
omissions. An unknown time translation and multiplication by any
power of two are harmless.

* If the simulated program runs forever, no window passes.
* If it halts, every sufficiently late window passes.

[Fixed.sparse and Script.sparse](../../../Rule30/DoubleRelayBobbinTrackLatchSparseFixed.lean)
apply to both fixed universal interpreters. The clock is still supplied
by the external moving reader. These are absolute differences in
ordinary Rule 30 ticks. No stationary sender is assumed to exist.
The listener needs unbounded timing precision. This distinguishes it
from the [modulo-seven listener](../../track/clock_repeat/README.md), which has
finite memory and requires intact intervals within each trial.

## Arithmetic

For a positive measured gap D, let G be its odd part. Compute

```text
B = (−1 − G) mod 2^60
```

Read B as **twenty octal digits, least significant first**. Accept if
the digits are a prefix of 4s and 6s followed by at least one zero and
then only zeros, with exactly one 6 in the prefix. There are just 190
accepted patterns, one for each position of a single high in a tape
of length 1 through 19.

For a tape u write B(u) for its base-eight encoding with 4 for low and
6 for high. Let u and v be the queues at the two launches, d commands
apart. The common clock period is a power of two, and the launch rank
has odd coefficient B(u)+1. Subtracting the two ranks and stripping
all powers of two gives the [exact identity](../../../Rule30/DoubleRelayBobbinTrackLatchInterval.lean)

```text
G + B(u) + 1 = 8^d · (B(v) + 1).
```

If d ≥ 20 the computed digits therefore reveal the first twenty tape
symbols, including the first absent symbol on every shorter tape.
If d < 20 the digit at position d is odd, so even a pair with too little
separation cannot pass. See [parity](../../../Rule30/DoubleRelayBobbinTrackLatchParity.lean).

The [width proof](../../../Rule30/DoubleRelayBobbinTrackLatchWidth.lean) shows
that every intermediate queue of a nonhalting input has at least two
highs. After the terminal loop starts, every queue has exactly one
high and at most 19 symbols. These facts hold inside a write as well
as at sweep boundaries. [The sparse receiver](../../../Rule30/DoubleRelayBobbinTrackLatchSparse.lean)
uses the first and twenty-first retained timestamps to guarantee d ≥ 20,
however irregular the drops. The proof covers missing commands.
Inserted pulses, timing errors and an autonomous physical connection
to the listener remain separate questions.
