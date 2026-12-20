# Two full eight-rule commands in one Rule 30 run

[Rank.Fixed.two](../../../Rule30/TrackSpoolSpindleReelRankFixed.lean)
proves the first two alphabet-controller commands of the fixed
eight-rule cyclic tag program on every encoded two-counter input.
The same finite row supplies **every tape and phase at epochs 0
through 96**, including the new controller words at 48 and 96.
An epoch is a full pass over the tape present at its beginning.
The theorem relates the observed configurations to the exact number
of individual cyclic-tag pops via `Code.elapsed`.

This is a finite execution result. The alphabet controller takes
many commands per instruction of the two-counter interpreter. The
first command doubles its array. The second checks for a zero
counter. For the standard fixed inputs the interpreter starts with
a decrement of a positive integer, so this particular check always
has a negative answer. The new tape still depends on the complete
encoded input.

## Replay at a manageable scale

With `orbit_fast` built, compare two one-hot encodings on the same
stock. The small program's payload is `1010`.

```sh
python -m research.track.spool.spindle_rank 1010 1,0
python -m research.track.spool.spindle_rank 1010 1,1
python -m research.track.spool.spindle_rank 01100101 1,1 1,0 --depth 2
python -m unittest tests.python.track.test_track_spool_spindle_rank
```

Each `width,mark` pair describes a frame containing `width + 1`
bits. Exactly one bit is high at the given zero-based index.
The first two runs start with nine input bytes and differ only at
lanes 2 and 6. The table displays decoded X letters for readability.
Each X letter stands for eight contiguous emitted sites.

| Selected frame | After first command | After next thinning | After second command |
| --- | --- | --- | --- |
| `10` | `10100` | `110` | `1010` |
| `01` | `01010` | `000` | `0` |

The [test suite](../../../tests/python/track/test_track_spool_spindle_rank.py)
compares every phase and tape to an independent one-pop-at-a-time
interpreter. It also toggles one generated site in each of the two
lanes to swap the one-hot mark midway through the run. All subsequent
raw samples agree with the alternate input. A single-lane intervention
is proved separately by [Reel.Lane.cause](../../../Rule30/TrackSpoolSpindleReelCause.lean).
The two-lane edit above is a replay test.

## How the next pass obtains the right ranks

[Burst](spindle_burst.md) physically writes a short zero or a long
payload. [Reel](spindle_reel.md) recovers a branch bit from the
emitted X strip. Each additional instruction can use that bit
again. Ordinarily a program deciding whether to keep every second
letter would need to know the lengths emitted by all earlier lanes.

The compiler has a useful constraint. Each selected short frame of
width W is a one-hot word. With its mark at j, expansion yields

```text
input         0^j 1 0^(W−j)
expanded      0^j P 0^(W−j)
```

Assign one mandatory zero to every slot **except the last**.
At each slot first emit P if the carrier says the mark was here,
then emit the mandatory zero if this slot has one. A mandatory
zero uses two mutually exclusive operations, one per possible
value of the carrier. Exactly one of these operations emits the
byte. This reassigns responsibility for identical zeros among
lanes and preserves the concatenated tape exactly. A width-zero
frame consists only of the mark and works under the same rule.

All low thinnings and the final high read select positions by a
power-of-two residue. The payload length is divisible by every
required stride. Inserting or omitting an entire P cannot change
any later residue. The stock therefore needs only the number of
mandatory zeros in preceding slots and a payload bit index. Neither
the position of the mark nor a running count of emitted letters
is needed to prepare the stock.

* [Rank.Fits.same](../../../Rule30/TrackSpoolSpindleReelRank.lean)
  proves exact word preservation under the zero reassignment.
* [Rank.collected](../../../Rule30/TrackSpoolSpindleReelRankLabels.lean)
  proves agreement for all translation-invariant position filters.
* [Rank.turn](../../../Rule30/TrackSpoolSpindleReelRankLow.lean)
  and [Rank.last](../../../Rule30/TrackSpoolSpindleReelRankPass.lean)
  connect those positions to both physical tapes of each turn.
* [Rank.physical](../../../Rule30/TrackSpoolSpindleReelRankTwo.lean)
  verifies the complete history for the stated template and length
  conditions.
* [Rank.expandGrid](../../../Rule30/TrackSpoolSpindleReelRankGrid.lean)
  proves that the template for the initial doubling uses only the
  number of initial symbols and fixed controller constants.
  [Rank.Fixed.layout](../../../Rule30/TrackSpoolSpindleReelRankFixed.lean)
  installs that grid on the actual fixed input.

## Layout and limits

Let M be the program length, n the first thinning depth and t
the second. The new stock adds

```text
(M + 2)t + (M + 2)²
```

operations to each [Burst](spindle_burst.md) lane. Each consumes 39
stock sites in 24 ticks. The t low turns use M + 2 operations each.
The last square block processes every potential high input, including
its variable-length expansion and a trailer. The input still
occupies one eight-cell byte per lane, with the original phase pilots
and zeros beyond the bank.

The observer reads scheduled windows, omits vacant tags, and
concatenates the surviving literal cells. It uses the low and high
phase values already produced at the first command's phase pilots.
The second command's phase changes have known dates on this family.
Reading a phase in this manner is distinct from a physical running
controller steering the grid.

The [fixed payload](../../../Rule30/DoubleRelayBobbinUniversalBinaryExact.lean)
has 3,518,437,309,546,496 bits, and both depths are 23. The quadratic
grid is far too large to replay on the fixed instance. Lean proves
the parametric construction. The fast runner checks smaller instances
of the same geometry.

The static template relies on known frame widths and one-hot marks.
It does not handle arbitrary changes of command shape or arbitrary
numbers of turns. It stores one persistent branch bit per lane
and includes fixed copies of the program in the stock. The halt
equivalence in the specialization belongs to the cyclic tag source.
A reusable bank accepting new control data and an intrinsic Rule 30
alarm are still needed.
