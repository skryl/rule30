# An indefinitely repeated Reel and Forward circuit

A generated [Reel](spindle_reel.md) letter can start a [Forward](../../forward/overview/README.md)
gate program, feed every later gate from the preceding gate's result,
and return to the literal X interface. A fixed ultimately periodic
background can repeat that entire cycle forever in ordinary Rule 30.

Each pass carries **one bit** between cycles. The circuit implements the
accepted high-phase lane with payload `[1]`. It does not execute the full
eight-rule source on arbitrary queues. The recurrence, gate handoff and
one-site intervention are new guarantees at this interface.

## Replay

```sh
python -m research.track.spool.spindle_thread 101 --gates 666 --cycles 5
python -m research.track.spool.spindle_thread 101 --gates 666 --cycles 5 --edit 1
python -m unittest tests.python.track.test_track_spool_spindle_thread
```

Here `6` is XOR. The first sweep starts with zero, reads three independent
packet operands `1,0,1` and goes through register values `0110`.
The CLI uses a flip and two holds on every later sweep. The two commands
above produce the following Z markers and emitted X letters.

| Cycle | Z pin | Next X | Z pin with edit | Next X with edit |
| --- | --- | --- | --- | --- |
| 0 | 0 | 0 | 0 | 0 |
| 1 | 0 | 1 | 0 | 0 |
| 2 | 1 | 0 | 0 | 1 |
| 3 | 0 | 1 | 1 | 0 |
| 4 | 1 | 0 | 0 | 1 |

The diagnostic changes one generated site **after** reading the pin on
cycle 1. The next register reads the changed bit. Every subsequent X,
Y and Z record in this example takes the alternative path. Both runs
start with exactly the same initial row. The first runs without edits.
A later Clear or Set can also erase the effect of an edit.

The replay constructs enough of one infinite row for the requested
light cone. Increasing the cycle count leaves the previous prefix
untouched. It uses the AVX-512 orbit runner where available. Tests
compare all 16 gate truth tables, raw four-site registers, literal X
and Y records, and arbitrary downstream stock.

## Coordinates and handoff

For a program of `n` gates define

```text
T = 692 + 312 n       ticks per cycle
W = 1021 + 456 n      westward displacement in the moving frame
t = T r               start of cycle r
j = −W r              frame origin of that cycle
```

Read each window at ordinary tick `t + age` and ordinary site
`j + offset + t + age`. Bytes in tag order run east to west.

| Age | Offset | Window |
| --- | --- | --- |
| 0 | 549 | X input, eight cells |
| 7 | 535 | Y header, twelve cells |
| 17 | 522 | Z header, eight cells |
| 31 | 496 | Y payload, twelve cells |
| 41 | 483 | Z payload, eight cells. The live pin is at offset 489 |
| 60 | 456 | Forward register with the complement of that pin |
| 372 + 312 i | −456 i | Register after i data gates, for 0 ≤ i ≤ n |
| T | 549 − W | X emitted into the next cycle |

A fixed Flip cancels the complemented carrier at entry. Each data packet
occupies 456 separate cells. At exit a Hold preserves the answer, and a
16-site outlet converts the four-cell Forward register to X in eight
ticks. The ordinary circuit moves west by `329 + 144 n` cells per cycle.
The observer simply samples the windows, with no selection of future
gates or insertion of data.

## Why repetition works

1. At the western edge of the Hold packet only the first site and the
   OR of the first two sites can affect the region farther west. This
   effective pair has period 12 through the release date, regardless of
   the operand, commands or evolving right exterior. The proof checks
   the open ends of all relevant packet evolutions.
2. The fixed pair determines a western preimage for the outlet and
   any chosen finite continuation. The preimage uses the command count
   and downstream stock alone. The first program can be changed by
   editing its disjoint command slots without changing that preimage.
3. For indefinite operation a reference with a blank eastern input
   has the same effective western boundary. A finite-state recurrence
   builds a left tail that shifts back into its original position
   after each reference cycle. Its stem plus period is at most
   `2^(2T)`. This is a proof of eventual periodicity. The replay
   generates the necessary prefix directly without enumerating a
   possible period that large.
4. The live operation has the same effect on that tail as the reference.
   It simultaneously generates the new X letter at the boundary.
   This restores the whole next-cycle hypothesis for either output.

## Lean results

All module names below start with `Rule30.TrackSpoolSpindleThread`.

| Suffix | Main result |
| --- | --- |
| `Check`, `Tape`, `West` | Open packet certificates, live register at every step and recovery of prescribed downstream stock |
| `Enter`, `Read`, `Exit` | Literal high-phase emission, one-cell Z intervention, physical entry and exit |
| `Mount`, `Cause`, `Board` | Finite gate program, independent packet sites and arbitrary further Spindle stock |
| `Boundary`, `Shadow`, `Periodic` | Effective boundary independent of the signal, blank reference and periodic preimage |
| `Loop`, `Forever` | `Thread.background`, `Thread.forever`, `Armed.visit` and `Armed.cause` for arbitrary cycle indices and both futures |

The first program and repeated program can differ but must have equal
packet counts. The western background depends on the repeated program
and its length. The first program's operands and initial register can
vary on that same background. Further work needs fresh writable storage
surviving repeated passes, dynamic control of the next source command,
and a physical halt event. These windows constitute a readout of a
running circuit, with no halt detector.
