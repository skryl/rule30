# Read each new answer along one slow path

[Short](../east_lamp_short/README.md) reads both state bits of an arbitrary
four-state transducer on this same path. [Double](../east_lamp_double/README.md)
uses two fixed input sites. [Mealy](../east_lamp_mealy/README.md) shows
the current input and both live bits together.

Use the same path for every program, starting pair, input and eastern
background. At tick t its center is

    x(t) = −12 − floor(6t/13).

Computing x takes a constant number of word operations. Each tick the
center stays put or moves one cell west. The reader sees the current
row only. It never changes a cell. No earlier sample, external clock
phase, table lookup indexed by time, or list of event dates enters the
test.

The three-input version accepts a sequence of arbitrary three-input
Boolean functions F, data bits d and control bits v, all chosen before
tick zero. Start with two live records A,B. At each step Rule 30
computes Z = F(A,B,d). A fixed 45-cell marker and **one unchanged
answer site** report a positive hit exactly at

    t = 41567 + 42900j    when Z_j = 1.

There are no other positive hits, including during startup and between
answers. A second test in the same neighborhood reports any chosen
pair of values for Z and v, including zero. It takes one more site.
The same tests work for all 256 functions in any order.
The [four-state transducer](../east_lamp_transducer/README.md) extends
this path to simultaneous observation of two arbitrarily programmed
next-state bits using a bounded repetition code for each input.

The path follows the writer. It sees each answer when produced or
passed to the next operation. It cannot fetch arbitrarily old values
from the [sparse archive](../east_lamp_archive/README.md). The program and
future data are preloaded. The active register has two bits.

## Fixed local test

Write z(i) for the bit at x(t)+i. Pack z(−38) through z(6) into a
45-bit integer M with the westernmost bit least significant. Compare
M with two constants for the chosen mode.

| Mode | Marker for f = 0 | Marker for f = 1 |
|---|---:|---:|
| Copy | 16988323792634 | 28842837922600 |
| Front | 9938641800340 | 7857043047595 |
| Rear | 25513814323259 | 18038015258838 |

For the three-input version use the rear row. A positive hit requires
either marker and z(76) = 1. To test a joint report (u,w), require
a matching marker with z(76) = u and z(46) XOR f = w. These are fixed
Boolean predicates on finitely many sites. The classifier for all
modes and all four taps fits in the 125-site interval from x−38 to
x+86, or radius 62 around x+24.

Each input slot carries an operation, a physical pin C and a polarity
f. Let D = C XOR f. The [input compiler](../east_lamp_stream/README.md)
makes the designated initial site equal to D. When a marker matches,
the four taps on that row are

| Offset | Bit |
|---:|---|
| 46 | C |
| 57 | C XOR (A AND B) |
| 76 | B |
| 86 | A |

Copy writes D, front writes A XOR (B AND D), and rear writes
D XOR (A AND B). At each slot the stored pair advances to B followed
by the new write. All 16 binary gate slots remain silent to these
markers.

## Three schedules on the same path

All indices start at zero. Both startup bits at +209 and +219 and the
eastern exterior from +698 are free. The following dates summarize
theorems about the output of the fixed local predicates.

| Schedule | Pulse mode | Tick | New answer |
|---|---|---:|---|
| [Direct archive](../../../Rule30/DrumEastLampReader.lean) | Rear | 7247 + 8580j | z(57) XOR f |
| [Two literal streams](../../../Rule30/DrumEastLampReaderControl.lean) | Front | 15827 + 17160j | z(76) |
| [All three-input functions](../../../Rule30/DrumEastLampReaderLogic.lean) | Rear | 41567 + 42900j | z(76) |

**Direct archive.** At step j let d be the literal bit at initial
site −10546 − 12540j. Compute Z = d XOR (A AND B) and advance to
(B,Z). The outgoing tap x+57 is exactly that initial site's +1 ray.
The marker supplies its polarity at the fixed date. Every data stream
works, including nonperiodic streams. See `archiveRay` and `archiveHits`.

**Two literal streams.** Initial sites −10546 − 25080j and
−23086 − 25080j hold d and v. A rear slot writes Z as above.
A front slot exposes Z at offset 76 while executing the control.
The new pair is

    (Z, B XOR (Z AND v)).

Changing just the j-th bit of the control stream and compiling both
initial rows leaves Z_j unchanged. It flips Z_{j+1} exactly when
Z_j is one. This comparison of two initial programs does not assert
that their entire backgrounds differ by one cell. See `literals`,
`coupledReports`, `coupledHits` and `influence`.

**All three-input functions.** Initial sites −48166 − 62700j and
−60706 − 62700j hold d and v. The first three slots implement the
[three-gate compiler](../east_lamp_logic/README.md). Write

    U = F(A,B,0)
    Δ = F(A,B,0) XOR F(A,B,1).

These gates prepare (U,Δ). The fourth slot admits d and computes
Z = U XOR (Δ AND d) = F(A,B,d). The fifth consumes v and exposes Z.
The continuing register holds

    (Z, v XOR (Δ AND Z)).

See `tableLiterals`, `tableState`, `tableReports` and `tableHits`.
The independent control v influences the continuing register. It is
distinct from the truth table F.

**Single-cell sampling.** As a simpler benchmark, sample x(t)+517 at
t = 10452 + 8580j. The literal bit is the result of slot j for any
zero-wait sequence of operations, even ordinary binary gates. For the
three-input schedule this reads every Z at t = 36192 + 42900j. See
`single`, `archiveSingle` and `tableSites`.

## Why the marker never fires early

Every command takes thirteen ticks. At a command boundary its 19 bits
sit at offsets −19 through −1 from the register origin. At a general
tick 13i+r with 0 ≤ r < 13 the reader is floor(6r/13) sites west
of that origin. Its 45-site window contains the whole cone needed to
compute command i+1. Evolve the packed marker M for 13−r steps by

    M ← M XOR ((M >> 1) OR (M >> 2)).

Read nineteen bits beginning at offset r + floor(6r/13). For the six
candidate markers and thirteen possible subphases, the only predictions
that occur anywhere in the command alphabet are the corresponding
fourth route commands at r = 6. That command always occupies
index 333 of the 660-command slot, counting from zero.

[Word](../../../Rule30/DrumEastLampReaderWord.lean) proves each proposed marker
actually occurs. The five commands after admission determine a
95-site western strip. Forward evolution checks that strip, and left
permutivity proves uniqueness. Along with 28 known eastern bits it
fixes the marker after 32 ticks. The taps follow from the same
admission packet. [Guard](../../../Rule30/DrumEastLampReaderGuard.lean)
excludes off-phase and off-command hits.
[Clock](../../../Rule30/DrumEastLampReaderClock.lean) proves `classify` at
every tick, even with arbitrary extra waits and intervening binary
gates. The dates in the table use zero waits.

## Finite initial data

[Finite](../../../Rule30/DrumEastLampReaderFinite.lean) proves two versions.

* With n data/control pairs followed by a repeating binary gate,
  `finiteReports` gives exactly those n reports for all time. The
  initial row is eventually periodic on the left and blank on the
  right. The analogous three-input result is `tableFinite`.
* With zeros on both sides of the finite interval
  [−10641 − 25080n, 697], `patchReports` certifies every tick from
  zero through 7247 + 17160n inclusive for the two-stream schedule.
  It makes no prediction about spurious hits after the stated horizon.

## Reproduce

The replay samples every ordinary tick and separately verifies the
single-site output ports. Its input 010 and control 101 give answers
110 at ticks 15827, 32987 and 50147. The table example uses majority
followed by parity.

```sh
make orbit_fast preload_fast
python -m research drum_east_lamp_reader 010 101
python -m research drum_east_lamp_reader 10 01 --a 1 --b 0 --tables e8 96
python -m unittest discover -s tests -p 'test_drum_east_lamp*.py' -v
lake build Rule30.DrumEastLampReaderLogic
```

All the named Lean results are in
`Rule30.DrumEast.Lamp.Stream.Reader`.
