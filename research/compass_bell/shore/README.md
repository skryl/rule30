# A stationary receiver for Bell

A physical signal can now travel from a [Bell](../overview/README.md)
launch to **one fixed site**, over an arbitrary distance. Observe
site 2 every tick for the eight-tick word `0???0?00`, where each
question mark allows either bit. The last zero completes the alarm.

The receiver has two different guarantees.

* At a launch with the specified medium between sender and station,
  the alarm at the arrival tick is equivalent to a marked one and
  a high data wire. The data wire is read from the actual launch row.
  All other cells outside that interval are free.
* If supplied with launch records, the receiver needs no timetable.
  It stays silent on every tick before the first marked record and
  forever on a stream with no mark.

**Generating that stream remains open.** For the full cyclic tag
history, the prescribed row differs from the untouched medium in at
most one cell. Finding a bound for that cell would already decide
whether the source reaches a mark. This is a transport result, with
a precise obstruction to using the suggested loading rule as a
universality proof.

## Crossing two directions

The medium consists of copies of this 260-bit integer, low bit first.

```
0xc91c7dca61a2e02eb3a227a4d62db9e44360574ff4d08f7656c60c5396ef17ea6
```

Write W for its bits indexed modulo 260. Site i at tick t reads
W(i+105t) on the unperturbed medium. Ray j going east reads
W(j+106t), and ray j going west reads W(j+104t). Every westgoing
ray numbered 0 or 19 modulo 52 stays zero. A difference on the ray
immediately to its right is protected. Rule 30 XORs the same lower
bit into the two versions of this ray whenever its predecessor
is zero. A high predecessor instead erases the difference.

Use the [shifted Bell index](../bridge/README.md) s. Set the
launch age A = 160s. On the unperturbed medium at this age, the
three cells at A+226 through A+228 have the following values.

| State | s mod 13 | Three inputs | Gate output |
| --- | ---: | --- | ---: |
| Empty | 10 | 110 | 0 |
| Other phase, zero | 7 | 000 | 0 |
| Other phase, one | 11 | 101 | 0 |
| Marked phase, zero | 1 | 110 | 0 |
| Marked phase, one | 0 | 100 | 1 |

The output is the next ordinary Rule 30 update at site A+227.
The third input follows westgoing ray Q = 2A+228. Only for a marked
one is ray Q−1 permanently zero. In the other cases it reads one at
departure or one tick later.

## Transmission from the live row

At tick A require the interval from −A−224 through A+227 inclusive
to agree with that phase of the medium. Let b be the bit at A+228.
It and the entire remaining row are unrestricted.

The observation at site 2 at tick T = 2A+226 is one exactly when the
command is a marked one **and b is zero**. A high b suppresses the
normal pulse at the marked gate. In the other four cases both choices
of b give zero at the station. The three earlier samples of the
receiver come from the undisturbed part of the medium. At the marked
phase the last eight readings are therefore

| b | Last eight readings | Alarm |
| ---: | --- | --- |
| 0 | 00010101 | Off |
| 1 | 00010100 | On |

[Entry.local_signal](../../../Rule30/CompassBellShoreDispatch.lean) proves
both directions of the test at T. The hypothesis concerns the
launch row only. It gives no guarantee about previous alarms.
The [earlier blank interval](../bridge/README.md) had insufficient
range even at a marked launch. The new interval needs an intact
periodic medium along the path.

## What can be loaded

For each supplied record put the literal head bit at its site Q in
the initial row. An empty head supplies zero. Leave every other site
on the medium. Records with the same Q necessarily agree on the bit.
Only at a marked one does this operation change a cell. Before the first
changed site can affect the station, every reading there agrees with
W. The alarm word never occurs on W. The first changed site sends
its bit over a protected ray.

[Loaded.correct](../../../Rule30/CompassBellShoreStream.lean) applies to
any set of records satisfying this loading rule. For a finite list,
`install` gives an explicit finite patch on fixed periodic tails.
There is no requirement to read only at particular instants.

Consider the four-phase table `1`, empty, empty, empty with phase 1
marked. Input `1` makes the first command append a new one, and
the second consumes it. The two supplied records have indices 167
and 94,016. The only changed site is 30,085,348. The data wire is
high at tick 15,042,560, the gate is low one tick later, and the
alarm first completes at tick 30,085,346. The initial row already
contains the record of the generated head.

## The encoding gap

Form the records of the source run up to and including its first
mark, or the entire stream if there is no mark. One can answer any
individual initial-cell query at i ≥ 1 using at most

```
1 + floor(floor(log₂ i) / 6)
```

source steps. Slot n contributes only at an address above 2^(6n).
This gives a computable function of one coordinate. It leaves
the last possible changed site unknown.

[Only one cell](../../../Rule30/CompassBellShorePrefix.lean) can differ on
this prescribed board. The theorem `support_cost` proves that if
all cells from B onward are unchanged, the source ever reaches a
mark exactly when it does so before step B. A uniform method to
supply such B would decide source halting by a finite search.
The input required for universality is an effectively produced
finite patch. A function that merely answers individual coordinate
queries does not meet that requirement.

## Verification

```sh
lake build Rule30.CompassBellShore
python3 -m unittest discover -s tests -p test_compass_bell_shore.py
python3 -m research compass_bell_shore --full
```

The complete short replay uses the same table with phase 0 marked
and checks all 54,307 stationary samples up to and including the
first alarm. The second-command example uses a reduced period for
the native replay. Its full first-hit claim is proved in
[Shore.generated](../../../Rule30/CompassBellShore.lean). Additional tests
start at the launch row with both values of b and two different
right continuations.
