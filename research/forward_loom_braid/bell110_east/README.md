# A waiting Rule 30 receiver with an open eastern input

Install one common western program at sites below −9. Put eight zeros at
−9 through −2 and a single one at −1. Every cell from 0 eastward is free.
Let ordinary Rule 30 run without intervention.

While the receiver waits, every 10,079 ticks it samples **three real cells
just outside its traveling header**. At tick `10079*k + 10055` read
`a,b,c` at sites 8,9,10. The local response is `b ? a : c`. A zero
returns the receiver to its starting condition and leaves the eastern
half open again. A one produces the first alarm, exactly 1,345 ticks
after that sample. No clocked external reader is needed to recognize it.

Two equivalent ways to spot the first alarm are available.

* Watch for the instantaneous word `1000011110110011101` at sites
  −890 through −872, in increasing site order.
* Watch for the vertical word `0111101010000` at site −878, in
  increasing time order. Its **start** coincides with the spatial signal.
  Confirming all 13 bits takes 12 further ticks.

Both tests hold at **all** possible start times through first detection,
including initialization and windows spanning returns. The proof makes
no claims about later traffic after an alarm.

## From a passing input to a regenerated contact

| Offset | Physical event |
| --- | --- |
| 0 | Sites −9 through −1 read `000000001`. |
| 1,005 | The Holly signal launches at −818. |
| 10,055 | Sites −7 through 5 contain command 1855, low bit first. Sites 6,7 read `01`. Sites 8,9,10 provide the live data. |
| 10,062 | Sites 0 through 7 contain 176 when waiting or 48 when firing. Only the enable bit at site 7 changes. |
| 10,079 | Eight blank sites and a new contact at −1. The contact bit is the complement of the multiplexer output. |
| 11,400 | A cleared contact announces itself by the two literal alarms. A high contact continues listening. |

The west is independent of the initial east. Its infinite extension is
ultimately periodic by the recurrence of its whole half-line after one
lap. The replay constructs only the exact finite part needed to cover
the requested backward cones.

## Replay

```sh
python -m research forward_loom_braid_bell110_east --check-strip --east 100001
python -m research forward_loom_braid_bell110_east --east 000001
python -m research forward_loom_braid_bell110_east --laps 2 --flip 0 8
python -m unittest discover -s tests -p test_forward_loom_braid_bell110_east.py
```

The first two runs differ initially **only at site 0**. The examples below
all have a blank east beyond the listed finite patch, starting the patch
at site 0. The runner checks both literals at every possible start through
first detection or the stated deadline.

| Eastern patch | Successive live triples | First alarm |
| --- | --- | --- |
| `001` | `111` | 11,400 |
| empty | `010`, `111` | 21,479 |
| `100001` | `010`, `010`, `101` | 31,558 |
| `000001` | `010`, `010`, `100` | absent through 31,558 |

The optional `--flip 0 8` is a separate intervention. On otherwise blank
east, it changes the first sample from `010` to `110` and advances the
alarm from 21,479 to 11,400.

## Lean guarantees and limits

Import [EastFirst](../../../Rule30/ForwardLoomBraidBell110EastFirst.lean) in namespace
`Rule30.ForwardLoom.Braid.Bell110Dock.East`. For every eastern row,
`initial` starts the receiver, `west` gives the common periodic tail,
`physical` identifies the actual three cells, and `Live.dispatch` proves
their output byte. `Live.earliest` equates each first alarm time with
`10079*(k+1)+1321` for the first successful sample `k`.
`Live.eventually` proves that the fixed spatial detector ever fires iff
some sample succeeds. The finite examples above are raw Rule 30 replays.

The uncontrolled east evolves continuously. These results do not grant
independent choices at successive sampling times. They leave open how to
keep a source quiet indefinitely, then ensure that a halt packet reaches
an active sample, even if earlier packets pass between samples. They do
not establish universality.
