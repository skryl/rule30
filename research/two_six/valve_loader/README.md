# One stationary input channel for the two-counter controller

`Rule30.Two.Six.Valve.Loader` gives the external observer a Rule 30
row as its entire input. At site −3, one bit per tick delivers the
program table and initial base-six record. An online tap search
runs simultaneously. When the last required tap is discovered
the full key is already available. The [Scout controller](../valve_scout/README.md)
can then operate on the same trajectory.

The external observer still has growing equality lines, shift
registers, moving probes and instruction logic. The stationary
site is the input channel. The halt alarm still requires the
controller and its accepted output ports. This does not prove
Rule 30 universality.

## Finite encoding

For a binary key of length `k`, the initial patch has `17+k`
cells, from `−2−k` through `14`, with blank tails. Coordinates
−2 through 14 are the usual marker head. To append bit number
`n` of the stationary stream, first simulate the existing word
with a zero at `−3−n`. If the predicted sample at tick `n`
differs from the target, put a one there. Rule 30's left
permutivity flips exactly that sample and leaves all earlier
ones unchanged.

The packed routine stores the western cell at bit zero. For
each symbol it shifts the word one position, evolves the
prediction for `n` ticks, and changes bit zero if needed.
`Loader.packed` and `Loader.fast_eq` prove this routine equal to
the finite source constructed from the general trace compiler.
`Loader.tight` shows that for every positive length some
stationary word needs that entire western extent when the
eastern head is fixed. The bound is for arbitrary binary
streams, without an optimality claim for valid programs alone.

## Self-delimiting reception

The key uses the stored-program header followed by an initial
record. Three-bit letters are little-endian. A run of `6`
letters encodes the initial label, base-six digits follow and
`7` ends the record. Its digits represent `2^X 3^Y`, padded
to length `X+Y+1`. No factorization is needed by the receiver.

The receiver accepts a prefix only if its recovered table
and valid single record reproduce that exact key. The proof
`Loader.sharp` rules out earlier and later completions, including
any longer prefix containing unrelated future bits. The live
search in `Scout` needs at least one tick per discovered tap,
so the key is ready before it is used. The external pipeline
makes all subsequent command, digit and alarm measurements.

## Lean statements

Build with `lake build Rule30.TwoSixValveLoaderFast`.

- `Loader.size`, `physical`, `emitted`, `calibrated` and `headed`
  establish the blank-tail size, exact time column and usable
  arithmetic head.
- `Loader.sharp`, `available`, `on_time` and `same` prove unique
  completion, handoff and matching execution under the decoded
  program.
- `Loader.correct` identifies the observer after transition
  `n` with the stopped predicate after `n+1` machine steps.
  `Loader.result` proves halting iff the common observer
  `Loader.alarm` accepts the packed initial row.

## Replay

```sh
python3 -m research two_six_valve_loader
python3 -m research two_six_valve_loader --halt
python3 -m research two_six_valve_loader --finish --max-rays 28
python3 -m research two_six_valve_loader --halt --finish --max-rays 28
python3 -m unittest tests.python.two_six.test_two_six_valve_loader
```

Both programs start with two zero counters. Their keys have 13
bits and their entire input patches have 30 cells. Only the
compiler sees the program and initial counters. The receiver
gets the physical row. The cap on moving sites is a replay
resource bound.

| Program | Boot | Control match | Full match | Full ready | Alarm |
| --- | ---: | ---: | ---: | ---: | ---: |
| Increment X and loop | 22,665 | 26,289,289 | 938,026,121 | 938,026,146 | 0 |
| HALT | 32,043 | 12,005,675 | 723,988,779 | 723,988,804 | 1 |

The full runs discover 28 taps using 75 and 77 candidate
comparisons. The shorter tests check every binary startup
word through length eight, several multi-label inputs and
both physical control blocks.
