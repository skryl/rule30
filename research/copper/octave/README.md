# A stationary report from a generated phase-five write decision

[Unison](../unison/README.md) compared two regenerated heads whose input
tapes had lengths two and four. Neither used the Latch payload. Here the
two inputs have the **same unbounded length** and differ in one source
letter. The deciding head controls the real 36-bit payload appendant.
Both runs are executing that same command when the stationary receiver
tests the bit.

The eight appendants are the existing [Latch pair](../../../Rule30/DoubleRelayBobbinTrackLatchPair.lean)
with payload `010`. A single finite-patch encoder and fixed periodic
backgrounds cover every width below. This family tests one selected
source letter after any number of halving sweeps. It does not handle an
unknown halt decision in a general interpreter run.

## The inputs and the source

Let R be any power of two. Take five tiles, each R letters wide. Their
first letters are `0 0 b 0 0`. All other 5(R−1) letters are arbitrary.
The input to the physical queue is the eight-bit encoding of each
letter. The two source queues thus both start with 40R bits.

After J = 200(R−1) ordinary commands the queue is exactly the Latch
input for `00b00`. There are no resets. The two shapes at command
K = J + 109 are as follows.

| b | Phase | Tape length | Head | Action |
|---|---:|---:|---:|---|
| 0 | 5 | 39 | 0 | Pop without writing |
| 1 | 5 | 27 | 1 | Pop and append 36 bits |

K exceeds the entire initial queue length. On zero the source reaches
the singleton at J + 200 and from then on has high triples every 40
commands. On one it stays productive without any high triple. In a
[diagnostic copy of that source](../../../Rule30/CopperOctaveBranch.lean),
suppressing just the high at K instead reaches the singleton 59
commands later. This verifies the importance of the generated write.

## The physical signal

[The encoder](../../../Rule30/CopperOctaveEncoding.lean) uses the word length
and a copy with the selected symbol erased to choose its clock and
placement. The ordinary queue uses the original word. There is no
additional selector input. The original tapes differ in one eight-bit
record, changing `10000000` to `01000000`. Their initial binary
ages therefore differ by exactly G = 2^(16R+1).

Write L = 2^K. In the zero run, command K occupies absolute binary
ages from 1116695691523 L up to 1116695691526 L. The one run stays
in that command over a much longer interval containing these ages
plus G. The rank K+1 tap reads zero at the start of the short interval
and one 2L units later. As in Unison, [bisection](../../../Rule30/CopperOctaveSchedule.lean)
selects a zero and a one exactly G apart. All the midpoint tests are
on a reference trace determined by R alone. Subtracting the initial
age of the erased word gives the contact delay shared by both choices
of b. The reference computation can be enormous.

At each of the two actual launches the raw cell on this moving rank
has its correct source value. At contact the same rank again shows
that value. A local low-trigger Canal plate sends a westbound packet
on zero. On one it closes permanently. Through contact the runs agree
at every column at or west of 41. With contact at tick T, the first
stationary `01` at sites 0 and 1 is at 130T + 201 on zero. On one
it never appears. A broken 13-tick heartbeat at site 0 gives the
same verdict. No timed external test selects the report.

The two [physical diagnostics](../../../Rule30/CopperOctaveDiagnostic.lean)
are distinct. Flipping the genuine launch bit invalidates every
original-head parse and reverses the contact bit. It might also damage
the plate. Flipping only the later contact on an intact board reverses
the entire stationary verdict. Neither edit occurs during the
[ordinary runs](../../../Rule30/CopperOctaveResult.lean).

**Limit.** The detector anticipates the eventual recurring triple by
recognizing a particular generated write. The opportunity is prepared
at installation. The report even precedes entry into the singleton.
This is a restricted source family whose decision is known to occur
at K. The general moving state proof still uses an unbounded reader.

## Verification

```sh
lake build Rule30.CopperOctaveResult
python3 -m unittest discover -s tests -p test_copper_octave.py
```

[The replay](copper_octave.py) checks actual source steps, the timing
overlap and the source omission diagnostic. The native tests evolve
short Rule 30 cones from the plate. The full installations, arbitrary
widths, unbounded continuation and permanent silence are Lean results.
