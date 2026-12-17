# Five sites or six ticks for a finite rewrite train

Use the [same row and fixed exteriors](../remote/README.md) as
the 64-cell receiver. Let D be its possible first arrival date.
The observers below run from tick zero on every ordinary tick.
They need no supplied schedule, phase or program length.

| Sites | Observation | Word | First positive tick |
|---|---|---|---:|
| 6 through 10 | Simultaneous, west to east | 00100 | D − 40 |
| 8 | Six successive readings, oldest first | 011101 | D − 31 |
| 6 | Eight successive readings, oldest first | 10101100 | D − 18 |

For any finite sequence of command rewrites the alarm condition
is that the returned state is zero. On any other result all three
tests remain silent forever. This includes the empty sequence.
[Beat.train](../../../Rule30/DoubleTapeRemoteBeatReport.lean) proves the
first and third rows, and [Beat.path](../../../Rule30/DoubleTapeRemoteBeatShort.lean)
proves the middle one. The date in a temporal test is when the
last bit arrives.

## What makes six samples sufficient

The [Elm crossing proof](../../../Rule30/HiddenTileElmCross.lean) for
generated queue launches identifies the western edge of a marker
travelling through period-101 material. The same local theorem
applies after a signed two-counter command. A negative result sends
the marker away from the receiver. A positive result sends it west.
[Arrival](../../../Rule30/DoubleTapeRemoteBeat.lean) transports the crossing
proof to this machine and [Stock](../../../Rule30/DoubleTapeRemoteBeatStock.lean)
covers the earlier computation. At site 6 the first change to the
101-tick rhythm completes the eight-bit word.

Site 8 exposes a different part of the marker. During ticks D − 46
through D − 31 it reads `0010111101011101`. Its last six samples
form a word absent from every phase of the undisturbed column.
[Tip](../../../Rule30/DoubleTapeRemoteBeatTip.lean) derives the signal from
the row and [Six](../../../Rule30/DoubleTapeRemoteBeatSix.lean) excludes
earlier matches, including windows spanning the arrival.

[Minimal](../../../Rule30/DoubleTapeRemoteBeatMinimal.lean) proves two lower
bounds on every valid input. All 32 five-sample histories already
occur at site 8 by tick 104. All 16 simultaneous four-bit words
occur at sites 6 through 9 by tick 100. Thus the first two tests
have minimum length for a time-independent predicate of consecutive
samples at the specified site, or consecutive spatial cells starting
at the specified site. This argument does not cover other positions,
nonconsecutive taps or auxiliary state.

## One physical intervention

In the [conditional debit](../remote/README.md), X rewrites a
pending command and Y consumes it. The ordinary six-bit report
requires both the selected X condition and Y = 0. Reversing one bit
at the command changes the first condition to its opposite.
[Beat.continuous](../../../Rule30/DoubleTapeRemoteBeatChange.lean) includes
the five overlapping windows across the intervention. The observer
never resets.

With X = Y = 0, select positive X and a 513-cell Y gap. Change site
407551 at tick 4453. The old date is 2801599. The three new first
reports are 2801559, 2801568 and 2801581 in table order. Without
the change the report stays absent.

```sh
make orbit_fast
python3 -m research double_tape_remote_beat 0 0 --gap 513 --edit --all
python3 -m research double_tape_remote_beat 0 0 --gap 513
python3 -m unittest tests.python.general.test_orbits tests.python.double_tape.test_double_tape_remote_beat
lake build Rule30.DoubleTapeRemoteBeatChange
```

The native and Python scanners both accept
`orbits.first(row, "011101", through, site=8, vertical=True)`.
They check the whole finite interval and require a complete word.
Eternal silence follows from the Lean proof.
