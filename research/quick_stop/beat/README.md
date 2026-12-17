# Two generated writes land on the heartbeat

An ordinary one arrives at **tick 22**, the second return of the
eleven-tick oscillator. It becomes the writer of **100**, which
arrives at **tick 154**, the fourteenth return. The two deliveries
are **exactly twelve beats apart**. Site 3 keeps its original
rhythm until an extra high at tick **923**.

Inverting the ordinary delivery cancels the break forever.
Restoring one cell in the next delivery then brings the break
back at tick **1022**. On either history, the three generated
sites must carry exactly 100 for the oscillator to break.

## The unmodified run

The stationary site 3 repeats **10101111100** from tick zero.
The moving Queue reader starts after a fixed four-tick warm-up.
Its cyclic tag program has two rules **1, 100**, with initial tape
**1**. Every tick is ordinary Rule 30 evolution. Neither the
program nor the receiver has a wire supplying the dates.

| Tick | Beat | Observation |
| ---: | ---: | --- |
| 4 | | The reader sees the original one at site 77 and selects rule 1. |
| 22 | 2 | The written one is high at site 93. This same bit selects the second rule. |
| 154 | 14 | The moving tape now consists of 100. The three data taps read 100 at sites 224, 220, 219. |
| 880 | 80 | The [local warning](../free_look/README.md) completes. |
| 891 | 81 | The [receiver](../free/README.md) first accepts an operand, 125. |
| 923 | | An extra high at site 3 completes 11101. |

On both delivery ticks the local seven-cell operand still misses.
A generated write and its reception at the oscillator are separate
events. After the break, every 45 consecutive samples at site 3
contain an eleven-step disagreement.

There is a direct phase check. At tick t inspect site 3 at
t−11 through t−8. Before the break, for t ≥ 11 these four samples
read **1010** exactly on a multiple of eleven. Both deliveries,
the warning and the accepted operand pass this test.

The moving reader uses [binary age](../binary/README.md) with
two ticks per age unit. The positions of the three final taps
in that frame are 70, 66 and 65. At command index two the eight
possible three-bit tapes have distinct comparison dates, from
138 through 250 in steps of sixteen. Only **100** has its date
on a beat. Only its date gives the literal 100 on the three
moving sites. The actual command path reaches that date.

## Interventions on separate copies

First invert site 93 at tick 22 in the second of two copies.
On each copy at tick 154 try all eight assignments to sites
224, 220, 219 in that logical order. Leave every other cell
alone and resume ordinary evolution.

| First delivery | Triple before intervention | Assign 100 | Any other triple |
| --- | --- | --- | --- |
| Unmodified | 100 | First break at 923 | Original rhythm forever |
| Inverted | 000 | First break at 1022 | Original rhythm forever |

The lower row needs just one further change to recover a break.
Set site 224 high at tick 154. The warning now completes at tick
979 and operand 125 launches at 990. In another control, inverting
the original site 77 at tick 4 alone prevents the break forever.

These interventions establish dependence on both generated
deliveries. An edited row need not remain a valid Queue parse.

## A productive comparison and an empty tape

Change only **initial site 80** to replace rule 100 by **101**.
The initial one still writes one at tick 22. This alternative
program keeps producing writes at arbitrarily late times and
never contains two adjacent zeros on its logical tape. Site 3
keeps its rhythm forever. The receiver has entered a permanently
quiet set by tick 440. Later writes occur outside its influence.
The ordinary logical delivery at tick 22 uses a different physical
tap here, low at site 95. The earlier site 93 is high on both runs.

Alternatively, changing only **initial site 73** on the original
installation changes the input to zero. The tape empties at
tick 10. The clock keeps running forever.

Use the same western background as the [site 3 clock](../free/README.md).
For the positive run place the integer below at sites 1 through
80 with the low bit at site 1, then zeros forever.

~~~python
0x3083260FD9E1924A5A8E
~~~

Initial site 73 holds the complement of the single input digit.
The moving header at 77 through 80 reads 1100 on the positive
and zero-input runs, or 1101 on the productive comparison. A finite
search chose the shared patch.

This is a fixed example of one ordinary generated delivery followed
by one reserved delivery. The alignment proof concerns those
deliveries. It leaves open an arbitrary number of harmless
deliveries followed by a causally effective terminal one.

## Verification

Import [QuickStopBeatPhase](../../../Rule30/QuickStopBeatPhase.lean).
The namespace is `Rule30.Quick.Stop.Free.Port.Beat`.

| Theorems | Checked claims |
| --- | --- |
| `laterRow`, `laterTap`, `actual`, `header`, `controls` | Warm-up and single-cell changes |
| `aligned`, `alternative`, `delivery`, `other`, `exhausted` | Raw parses, moves, dates and physical locations |
| `ordinary`, `missed`, `restored`, `values`, `outside` | Exact interventions |
| `decision`, `truth`, `intact`, `permanent`, `port` | All sixteen assignments and both positive histories |
| `link`, `writes`, `negative`, `interrupted` | Parsed 100, indefinite productivity and all-time controls |
| `pulses`, `reportsInPhase`, `selected` | Local misses, phase readings and three-bit comparison |

~~~sh
python3 -m research quick_stop_beat --edits
python3 -m unittest discover -s tests -p test_quick_stop_beat.py
lake build Rule30.QuickStopBeatPhase
~~~
