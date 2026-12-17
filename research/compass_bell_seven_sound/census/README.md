# A period-13 oscillator that ignores false empty tapes

A single eight-appendant cyclic tag program takes every binary data
word. Initialize one Rule 30 row. Check **0010 at sites −3 through 0**
at every tick, including zero. It appears exactly on the inputs where
the tag queue empties. The first appearance replaces the ordinary
0011 and breaks the period of site 0. The fixed **00 at −32, −31**
first appears 98 ticks later. Both detectors stay silent forever
on all other inputs.

The input criterion is that **two plus the number of ones is a
power of two**. The [previous population test](../population/README.md)
chose a bracket from the number of ones. Here every length has one
command horizon, strobe rate, selected ray, control template and
physical width. One selector bit is hidden from the control template
and the timetable. The corresponding moving Queue cell provides it
to the controller through actual Rule 30 evolution.

## The four outcomes

Split a nonempty word into its first bit b and remaining word v.
An empty word uses b = 0 and empty v. Write n for the length of v,
r for its parity and k for 2 + b + ones(v). These four examples
share the same geometry and horizon K = 157.

| Data | k | Contact | Literal filter | Real command at contact | Break |
| --- | ---: | --- | --- | --- | --- |
| 00000 | 2 | High | Pass | Empty | Yes |
| 10000 | 3 | Low | Pass | Copying a group | Never |
| 01111 | 6 | High | Reject | Copying a group | Never |
| 11111 | 7 | Low | Reject | Copying a group | Never |

The third row genuinely parses as an empty queue at the selected
address. Its actual command is consuming a generated one and writing
a fresh group, with the contact strictly between the two boundaries.
The oscillator ignores the false empty tape. Such pairs of true and
false highs defeat every finite automaton, even when the automaton
receives the complete redundant cyclic tag tape. They exist at equal,
arbitrarily large lengths with b = r = 0.

Holding v fixed and changing b preserves the entire half-row strictly
west of the contact at its arrival tick. A diagnostic change to
**only the contact cell** exchanges the alarm outcomes for b = 0
and b = 1. In particular, editing a positive removes every empty
parse at that instant, keeps the oscillator in phase forever and
suppresses both alarm words. A separate earlier edit on the same
ray removes every empty parse at contact. The alarm switch is proved
for the edit at contact.

## The source program

Use A = 1000, D = 0010, B = 0 and Z = 00000000. The eight appendants,
beginning at phase zero, are

~~~
ε   A   B   Z   A   A   D   ε
~~~

The literal tape contains 2n+5 eight-cell slots. The first n+2 slots
encode each data zero by a one at offset 3 to write Z. Put the
selector slot first for r = 0 and second for r = 1. The other of
these first two slots is blank. Follow them with v's zero slots.
Next come the slots for b, v and a final constant one, which write A
at offset 4 for each one. The last slot writes D at offset 6. The
second copy of the data gives a direct inverse to this encoding.

After consuming the original tape the queue consists of n+3−k
copies of Z and then A^(k−1) D. Once these zero groups have passed,
a block of 4k commands halves an even k, keeping the delimiter.
An odd k = 2m+1 changes the queue to A^m B at phase 4. If m = 0
one more step empties it. If m > 0 the machine enters a permanent
cycle copying A. Every true exhaustion from A^(k−1) D therefore
takes exactly 8k−3 commands, for a total

~~~
K = 8(2n+5) + 8(n+3−k) + 8k−3 = 24n+61.
~~~

The number of generated halving passes is unbounded. Every earlier
legal command has a low empty-tape cell. Every negative has
arbitrarily late productive commands.

## Which contact is real

Let E(v,b) be the launch rank of the original tape and let H = 2^(3K).
The candidate age in strobes is H−E(v,r). Its physical tick is T,
this age multiplied by the common strobe period P. The installer uses
the parity of v and the rank of a copy with the selector replaced by r.
It never runs the source to count the halving passes. The observer
has no access to T and checks every tick.

For b = r, the absolute rank at contact is H, the formal empty launch
at K. For b different from r the displacement from H is

~~~
(1−2r) (2^(61+24n) − 2^(10+24r)).
~~~

The two possible nonzero displacements have different dyadic orders.
Two rate controls set both taps low while preserving every earlier
empty-tape calibration. The matching case always gives a high.
The contact becomes the highest cell of an eight-cell packet, with
all cells farther east unconstrained during the physical test.

## The local circuit and first error

The controller [accepts any Boolean formula](../../../Rule30/CompassBellApertureSevenSoundRelayGate.lean).
Its lower seven packet cells spell the low bits of 50. The controlled
cell q changes the packet from 50 to 178, setting the register to
state 3 or 4. A [Barrington program](../../../Rule30/TwoBarrington.lean)
increments the register modulo five on a true formula and leaves
it unchanged otherwise. Each control literal appears on a single
site at its command launch. A new six-tick suffix of width eight
and packed value 80 restores the entire western preparation and
emits a high precisely for states 0 and 1. The resulting cell is
the conjunction of q and the formula.

For this application a fixed formula at length n reads only the
individual v bits. It tests whether 2 + ones(v) + r is a power of
two. Its construction branches on unevaluated atoms, with constant
tests at the leaves. This supplies a second computation of a
necessary condition. On the parity-matched subfamily the formula
alone can decide the answer. On the full domain both inputs to
the physical conjunction are essential.

With N commands in the formula controller, the release tick is
U = T + 39N + 6. Write m = 40(P/533) E(v,r). The first phase
error occurs at F = 130U + 961 + 1677m. The oscillator remains in
its ordinary cycle at **every** earlier physical tick. The same
period-533 medium carries the signal to further stations at
increments of 1677 ticks. Among equal-length v, either T or F
recovers v uniquely.

## Scope and checks

The statement covers one program with the specified slot syntax,
a bounded horizon for each input length and a single tested delivery.
The receiver does not yet discover an unknown stopping time for
an arbitrary tag program. The price of eliminating the bracket
includes a potentially exponential literal controller and a very
large precomputed clock. No observer intervention, source-step
schedule or phase computation is used in the installed run.

Import [CensusFamily](../../../Rule30/CompassBellApertureSevenSoundCensusFamily.lean).
The namespace is `Rule30.Watched.Control.Seven.Edge.Sound.Census`.

| Claim | Theorems |
| --- | --- |
| Raw tape, source transitions and timing | `extracted`, `loading`, `accepted`, `rejected`, `recurrent` |
| One geometry and continuous observation | `family`, `all`, `direct`, `receiver`, `separate` |
| Commands and high false contacts | `rawMoves`, `history`, `crossing`, `ghost`, `contactIff` |
| Selector and literal controls | `shared`, `literal`, `predicate`, `qualify` |
| Physical diagnostics | `positiveRun`, `negativeRun`, `restores`, `reversed`, `erasedEarly` |
| Nonregular even with a matching selector | `Language.collision`, `Language.hard`, `Language.rawHard` |
| Positive-duration simulation | `sim`, `initializedRaw` |

The Python source replay checks every command through K and verifies
the rank at contact. The optional demo builds four small Rule 30
cones for a one-literal test, beginning with the free controller
input. It checks both receivers at every tick on each cone.
Only the double high gives a phase error at 52441 and adjacent
zeros at 52539. The Lean statements cover the full Queue installation
and the infinite silence of rejecting runs.

~~~sh
python3 -m research compass_bell_aperture_seven_sound_census 01111 --demo
python3 -m unittest discover -s tests -p test_compass_bell_aperture_seven_sound_census.py
lake build Rule30.CompassBellApertureSevenSoundCensusFamily
~~~
