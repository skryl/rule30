# A common Flare angle for all Penta reports on one row

[Bearing](../../../Rule30/QueueDialBearingResult.lean) mounts the
[Penta calendar](../../penta/tempo/README.md) once, before the first report.
Every report ray has infinitely many genuine echoes at Flare phase 92.
An external observer who only gets an unbounded subsequence of report
numbers can use one such echo per number and still detect termination.

**The contacts are moving.** Their common background phase does not
install the nine-cell [Pin](../../flare/pin/README.md) receiver. A phase match does
not certify that a contact belongs to a report. The external observer
still identifies the command, its ray and a valid time on it.

## One finite patch

The [seed](../../../Rule30/QueueDialBearingLiteral.lean) has Flare bit `38+i`
at every site i below zero, then

```
10 · literal input · rectangular queue table · 1
```

followed by zeros. It contains no report number or chosen retry.
The table is fixed across all source machines and counter states.
The left period is 143. At tick one the right-moving field still
has a Flare half-line. It supplies a [finite bound](../../../Rule30/QueueDialBearingScale.lean)
for finding every advancing tap. The table can be read from each
launch. The moving band uniquely identifies the entire current tape
and its launch rank, with a unique positive wait to the next launch.

## Echo geometry

Write P for the moving period, n for the binary command number, j = 3n,
v for its current tape and i for the ray at rank j+1. The orientation b
is the initial moving bit on that ray at tick one. For every retry k
the [raw head](../../../Rule30/QueueDialBearingHead.lean) appears at

```
T = 1 + P · 2^j · (body(v) + 4 + 2b + 8k)
A = i + T
```

The calibration term 2b cancels the initial polarity on the new
periodic west. These are repeated readings of a command. A late retry
can occur after the next command has opened.

The [required phase](../../../Rule30/QueueDialBearingSelect.lean) is

```
38 + A + 39T ≡ 92 mod 143
T ≡ 118 (54 − i) mod 143
```

The second equation follows because 118 inverts 40 modulo 143.
Its right side depends only on the ray, which can be calibrated before
following the queue. The step between retries is a power of two.
Consequently **each block of 143 consecutive retries contains exactly
one match**. The selected time still depends on v. The report calendar
alone gives no absolute date.

For k at least 200, [Reach](../../../Rule30/QueueDialBearingReach.lean) gives
`T/2 < A < T`. The spatial condition `32T + 22 ≤ A` in the existing
Pin installation therefore fails, even at perfect phase. A receiver
which can operate at these locations without preparing a new western
strip for each visit remains open.

## Independent checks

```sh
lake build Rule30.QueueDialBearingResult
python3 -m research queue_dial_bearing
python3 -m unittest discover -s tests -p test_queue_dial_bearing.py
```

The native checks use small literal cyclic tables. With a singleton
rule appending 1 and a singleton input 1, AVX-512 reads an initial high
at tick 35,873 and a generated high at tick 286,209 on the same row.
The two contacts have opposite calibration bits. The proof for the
full five-phase compiler is in Lean.
