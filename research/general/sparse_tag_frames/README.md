# A nonregular tag language with a stationary alarm and a passive frame reader

[Preview.construction](../../../Rule30/SparseTagConstruction.lean) supplies
the full [plan interface](../../../Rule30/Plan/Pass.lean) for the
[14-phase table](../sparse_tag/README.md) on **every finite binary tape**.
The initial tape can be empty. Each row has a finite patch between
the same alternating left exterior and blank right exterior.

There are two distinct readouts.

* **Physical alarm.** Watch for `0010101101010` at −12 through 0
  on every ordinary tick. Its occurrence is equivalent to a one
  reaching phase 3 of the source. A negative tape stays silent
  forever. The detector has no input from the reader.
* **Passive reader.** At each live checkpoint a finite window
  determines every slot in the padded source frame. The reader
  extracts the initial word and the elapsed depth, then computes
  that many source passes externally. It can ask for more cells.
  Its time, space and reading radius have no constant bound.

No finite automaton reading the original tape once can decide all
outcomes. There is a [computable first-mark deadline](../../../Rule30/SparseTagDeadline.lean)
for this table. The construction proves neither a universal source
nor a causal link from an independently evolving tag head to the
alarm. It recognizes a decidable language by a comparison prepared
from the input.

## [Can the reader use the alarm's own inputs?](../sparse_tag_shared/README.md)

[Shared.construction](../../../Rule30/SparseTagShared.lean) now gives a
second full construction with linear patch size. The right edge
depends only on the input length. The reader recovers the original
bits from a [specific site](../../../Rule30/SparseTagOperand.lean) inside
each of the physical first-comparison packets. The 171-site
[Curtain detector](../../hidden_tile/curtain/README.md) operates independently.
Later tests are prepared during installation. The windows,
reader computation and matching of frames remain external.

## Reproduce the checks

~~~sh
lake build Rule30.SparseTagConstruction
make hidden_tile_pin orbit_fast
python3 -m research sparse_tag_frames 01 --depth 1
python3 -m research sparse_tag_frames 00000000001000 --depth 1
python3 -m research sparse_tag_frames 01000000001000 --depth 2
python3 -m unittest discover -s tests -p test_sparse_tag_frames.py
~~~

| Input | Depth | Tape recovered from the padded frame | First stationary hit |
| --- | ---: | --- | ---: |
| `01` | 1 | `0100000` | 120,768 |
| `0000` | 2 | Empty | Never |
| `00000000001000` | 1 | `0001000` | 202,776 |
| `01000000001000` | 2 | `01000000001000` | Never |

The [replay](sparse_tag_frames.py) evolves one Rule 30 row through
every detector tick up to the comparison cutoff and 68 more ticks.
It independently checks the recovered frame against a tag run.
The proof establishes permanent silence. The smaller
[simulator layout](https://rule30.computer/#circuits?demo=growth&mode=sparse&t=29784)
uses the same stationary word and different timing, with no archive.

## The installation

Let n be the input length. Build the [pair tables](../../../Rule30/SparseTagAlarm.lean)
of total length H. The installer writes two copies of those tables
and adds K−H zeros followed by K−H ones. The [capacity K](../../../Rule30/SparseTagClock.lean)
depends on n and H, with K ≥ max(8,H). The added packets contribute
no imbalance. Of the 2K packets let h be the number of ones.
The [comparison proof](../../../Rule30/SparseTagPad.lean) gives the first
hit at 1224 + 14280K + 1326h when h < K. It uses h only in the proof
of the timing. The installer never needs this count.

Preserve the comparison board through site 20000K. On positive
inputs the first hit comes before an eastern change could reach
the detector. On negative inputs at tick 68+15606K a permanent
alternating stripe already covers site −7. Its value there is one
and the detector requires zero. This protects the negative outcome
against every later signal from the archive.

The next 2n+2 cells hold the archive, ending at site J = 20000K+2n+2.
Read from east to west. Start with one, write each bit b as 1b,
and end with zero. In the frame moving right at speed one,
the next bit at a given index is its XOR with the OR of the two
preceding bits. Apply this transform J times to the archive before
installation, taking zeros before the first bit. The [patch length](../../../Rule30/SparseTagMount.lean)
is J + 1 + 4(68+15606K) + 8, at most quadratic in n.

## Recovering time from a window

At physical time t the rightmost one is at P = J+t. The leading
2n+2 cells have undergone exactly P transforms. From the right
edge, each transform has a unique [two-bit inverse](../../../Rule30/SparseTagArchive.lean).
Invert P times, read through the terminator, recompute J and
subtract it from P. Neither the tape length nor t is an input to
this calculation.

There could be other ones outside a short window. For a radius
r ≥ 30000 put q = floor(r/30000)−1. The [reader](../../../Rule30/SparseTagView.lean)
requires 128 consecutive zeros beginning at q. This suffices at a
live checkpoint for two reasons.

1. If t ≤ 512K, the packet track near the origin still contains a
   one in every such interval beginning below K. Hence q ≥ K.
2. If t ≥ 16320K, the input must be negative. The permanent stripe
   advances at least two sites every nine ticks. A blank interval
   at q implies t < 68 + 15606K + 9(q+4).

In either case [the radius proof](../../../Rule30/SparseTagFence.lean) gives
P ≤ 30000(q+1) ≤ r. Every r ≥ 30000(P+2) passes the test, since q
then lies past the actual right edge. Python stores long observed
runs of zeros compactly and inverts progressively wider prefixes
until the terminator appears.

## Why the two time ranges suffice

A padded source frame of depth d has m = 7^d max(1,n) cells.
Let G(m) round floor(log₂ m) down to the nearest member of
8, 2048, 524288, …, with a minimum of 8. Each member is 256 times
its predecessor. The [checkpoint age](../../../Rule30/SparseTagClock.lean) is

    d + 256 (G(m) − G(max(1,n))).

A nonreporting frame advances by 1 + 256(G(7m)−G(m)) ticks.
The spacing of G and the choice of K put every checkpoint in one
of the two time ranges. A positive input reaches its reporting
frame in the early range by the [source bound](../../../Rule30/SparseTagFrames.lean).
The reporting frame has a longer final allowance, computed from
its width, sufficient to include the first hit. No requested
window or elapsed time is supplied to Rule 30. The clock is part
of the proof relating the two computations.
