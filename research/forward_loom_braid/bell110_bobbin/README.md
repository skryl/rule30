# Bobbin on a stationary receiver with a 21-cell program

On one Rule 30 orbit, the fixed [Bobbin](../../forward_loom_bobbin/fifo/README.md)
table accepts arbitrary binary input. An **external reader** supplied
only the initial row reports exactly when the original tag queue
eventually empties. The same orbit carries a stationary
[Ladder](../bell110_ladder/README.md) receiver that makes
any prescribed finite number of attempts. The gate measures a local
event. Agreement with queue exhaustion is a separate requirement.

## Installation

Choose n ≥ 0 once. The west is the same Ladder control for every tape,
with n waiting commands and one release. Farther west it is a fixed
period-101 background. The east, starting at site 0, consists of

1. three copies of X, where X is `01000` and Y is `00100`,
2. one X for each input zero and YX for each input one, in order,
3. one X and one zero,
4. the 21 program bits `10000 00100 01000 0 00110` and then all zeros.

The program is `0xc0881` low bit first. Its entire moving suffix
returns every 256 ordinary ticks. The appendant lengths 5, 5, 5, 1, 5
are fixed. The reader finds the program without receiving the tape
length or any cutoff. Among sites 3, 8, 13, … exactly one is high.
It lies seven sites above the first program bit. Everything below the
program down to 0 supplies the initial tape. No longer valid code
agrees through that high site unless it encodes the same input.

## The external work

The reader recovers the launch age from those literal cells. At each
candidate launch it compares moving bands of the actual orbit. An
address of rank j uses a shift of 256·2ʲ ticks. Any differing cell
can certify the band test by comparing from the next cell up to the
header. The rightmost difference is sufficient. A longer comparison
can cost more. The reader still needs an unbounded search and
comparison, and it follows the generated schedule of launches.

Only a verified launch can authorize the next move. This avoids
counting an intermediate empty band. Write L = 45 + 10|w| + 15#ones(w).
If the original input w first empties at command k, the reader
reports at command L+k of the compiled run. Beyond the first input
sweep, whole queues agree at this same offset. There is no bound on
the number of commands that the moving queue can execute. The number
of stationary samples remains fixed by n.

## Why the raw tape needs framing

Consider an alternative installation with the original tape immediately
before the same 21 bits and blank east. Any western data are allowed
as long as they are shared across inputs. The empty tape halts. For
each m ≥ 0, take a **nonempty input equal to those 21 program bits
followed by 1+5m zeros**. Its FIFO of one positions starts at write
residue 2 with digits 0,2,1,3,4. Two sweeps give residue 4 with
digits 4,1,2,4,1. This state survives forever.

The two initial rows agree through site 21+5m and everywhere west.
Any positive report on the empty tape that uses a finite eastern
extent can be reproduced by choosing m sufficiently large. This
rules out every eventual fixed local pattern in that raw layout.
It also covers moving finite windows of varying dimensions. The
X/Y format removes this ambiguity. It does not guarantee a correct
physical alarm.

## Lean

Import [BobbinReader](../../../Rule30/ForwardLoomBraidBell110BobbinReader.lean)
in namespace `Rule30.ForwardLoom.Bobbin.Port`.

* [Veto](../../../Rule30/ForwardLoomBraidBell110BobbinVeto.lean) proves the
  raw-input obstruction. [Prefix](../../../Rule30/ForwardLoomBraidBell110BobbinPrefix.lean)
  proves marker uniqueness and prefix recovery on the compiled input.
* [Clock](../../../Rule30/ForwardLoomBraidBell110BobbinClock.lean) mounts the
  program on fixed backgrounds. [External](../../../Rule30/ForwardLoomBraidBell110BobbinExternal.lean)
  relates visits to the original command sequence.
* [Band](../../../Rule30/ForwardLoomBraidBell110BobbinBand.lean) gives the
  comparison test. `exactReader` and `firstTime` prove the report
  equivalence and exact timing for the row-only reader.

## What the stationary receiver gets wrong

The empty input and input `0010` have opposite outcomes. The latter
starts at write residue 4 with only digit 2, which belongs to the
permanent survival family. Both **compiled** inputs put `101101` at
sites 8 through 13 at tick 10,055 on the infinite receiver. That
includes a contiguous `0110`. Both produce their first spatial alarm
at tick 11,400 on every finite ladder and on the infinite receiver.
[Collision](../../../Rule30/ForwardLoomBraidBell110BobbinCollision.lean)
proves this directly. The empty input's second compiled command ends
at tick 37,580,965,120. Its alarm arrives long before that.

There are also pairs of equally long inputs that agree on arbitrarily
long initial regions. Start each with 5m zeros. End the first with
`0001` and the second with `1000`. Only the first empties. The
compiled tapes have the same length and their rows agree at every
site below 25m+16. A sound spatial alarm whose easternmost cell is
j must wait at least 25m+16−j ticks on the first input. For every
fixed number of samples, some such pair presents identical gate
values. See [Finite](../../../Rule30/ForwardLoomBraidBell110BobbinFinite.lean).

## Replay

```sh
make orbit_fast preload_fast
python -m research forward_loom_braid_bell110_bobbin '' --samples 2 --dates 4
python -m research forward_loom_braid_bell110_bobbin 0010 --samples 2
python -m unittest discover -s tests -p test_forward_loom_braid_bell110_bobbin.py
```

The raw simulation checks the moving program, successive gate windows
and every possible alarm start through the first hit or final alarm
date. `--dates` separately computes the source calendar using queue
arithmetic. The long dates in that list are symbolic values.
