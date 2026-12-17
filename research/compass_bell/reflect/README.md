# A two-cell alarm for a generated signed count

A literal tag tape can make the system rewrite the queue many times
before the first mark. These tapes allow any number of internal
separators in any order. For this family, **01 at sites 0 and 1**
of a single Rule 30 orbit occurs if and only if the tag program
ever reads a one at phase 2. An observer can watch those two sites
on every tick. Missing forever is part of the theorem.

The encoder prepares two amounts without comparing them. Different
source tapes can give exactly the same row. This is a halt reduction
for a decidable family. It does not recover the successive queues
from the physical rows or settle universality.

## How the tag program works

Use the [six-phase table](../../../Rule30/CompassBellApertureDigits.lean).
Each command consumes the head, conditionally appends a word if the
head was one, then advances the phase modulo six.

| Phase | 0 | 1 | 2 | 3 | 4 | 5 |
| --- | --- | --- | --- | --- | --- | --- |
| Append on one | empty | 010 | empty | 100 | 010 | 001 |

Write U for 100, D for 010 and E for 001. The [input grammar](../../../Rule30/CompassBellReflectTape.lean)
consists of zero or more blocks `ab0cd0` followed by one block
`ab0cd1`. Choose a, b, c and d independently in every block.
The original input cannot mark. Its first pass produces, in order,
D for each b, U for each c, D for each d that was one, and finally E.
Every word over U and D is possible before E.

On each pass over this new body, D always copies itself. U survives
only at odd positions, counting from zero. If E begins at phase 0,
its last bit marks. If it begins at phase 3, the whole record returns
with the surviving letters and a fresh E.

## Why it stops

Start a signed number z at −1. For U subtract one. For D replace
z by −1−z. Both operations flip parity. E marks if z ends odd.
Otherwise the [next body](../../../Rule30/CompassBellReflect.lean) has rank
⌊z/2⌋. Prove this locally on each letter by running the old and
new rank calculations together, beginning at −1 and ⌊−1/2⌋.

Thus every nonzero rank eventually reaches an odd value. Zero
stays zero [forever](../../../Rule30/CompassBellReflectCycle.lean), even
if the queue keeps changing before settling into a cycle.

## What the installer does

The [two lengths](../../../Rule30/CompassBellReflectTally.lean) m and n begin
at 0 and 1. Each D swaps the tracks. Each token, including D, adds
one to the second track. Their difference is z and their sum is
one plus the number of tokens. Alternatively, [one bit of state](../../../Rule30/CompassBellReflectRoute.lean)
suffices to route all these contributions. Read the tokens from right
to left, beginning on track two. Emit a mark on the selected track,
switch tracks after each D, then emit one final mark. This routing
fact concerns the two operands. Preparing the west side of the
physical row also requires the control compiler.

The [actual detector](../../../Rule30/CompassBellReflectAlarm.lean) uses the
[Cargo comparison](../../../Rule30/CompassBellApertureCompare.lean) with both
payload bits zero. With a common padding c, the first report times are

| Condition | First 01 |
| --- | --- |
| m < n | 60(c + m) + 60 |
| m > n | 60(c + n) + 61 |
| m = n | never |


Zero padding works for eventual detection. To relate each source
command to two ordinary Rule 30 ticks, put A = ⌊N/2⌋ + 1 for input
length N and B = N + 3A(⌊log₂ A⌋ + 1). There are at most A triples
and the magnitude of the initial rank is at most A. Any first mark
is strictly before command B. Padding by ⌊B/30⌋ prevents an alarm
before tick 2B. The Lean simulation uses an existential relation.
It does not give a decoder for an intermediate tag state.

## Signed walks and a test

The [walk input](../../../Rule30/CompassBellReflectWalk.lean) begins with
`010000`, ends with `000001` and uses `0x01x0` between them for
each bit x. The opening D takes z to zero. A one writes DUD for
+1 and a zero writes U for −1. An alarm means unequal numbers
of ones and zeros. The literal inputs for i ones followed by j
zeros therefore distinguish every pair of prefix lengths. No
finite automaton reading the raw tape can give the right answer
even on this subfamily.

~~~sh
lake build Rule30.CompassBellReflectRoute
make orbit_fast
python3 -m research compass_bell_reflect 111101
python3 -m research compass_bell_reflect 1010
python3 -m research compass_bell_reflect 010111 --literal --compact
python3 -m unittest discover -s tests -p test_compass_bell_reflect.py
~~~

The [replay](compass_bell_reflect.py) of 111101 visits signed ranks
4, 2, 1, first marks at command 194 and first reports at tick 1,321.
The balanced 1010 remains silent. The [tests](../../../tests/python/compass_bell/test_compass_bell_reflect.py)
compare the source interpreter against all 4,368 records of up to
three blocks and all 2,047 walks through length ten. They also
compare the scalar Python and automatic Rule 30 runners.

## A packet encoding without either count

A [second construction](../../../Rule30/CompassBellReflectTiles.lean) uses
the [stationary population test](../../hidden_tile/balance/README.md). For a walk,
use the step bits directly. For the full grammar, use the one-bit
routing pass described above. Prepare the XOR of every ordered pair
of these bits. Each XOR selects a fixed 8,280-cell packet. Neither
count is needed. Writing all pairs costs quadratic space.

If the two populations are m and n, exactly 2mn packets represent
a one. That is strictly less than half of (m+n)² precisely when
m differs from n. The physical detector looks for `0010101101010`
at sites −12 through 0 on every tick. Its decision agrees with the
two-site version. One implementation stores two amounts, the other
spends space on pairwise comparisons.

~~~sh
make hidden_tile_pin orbit_fast
python3 -m research compass_bell_reflect 10 --packets
python3 -m research compass_bell_reflect 000101 --literal --packets
~~~

The installer computes the XORs. The detector performs the population
test. Neither construction selects a command time for an observer.

## A linear packet layout

[Direct](../../../Rule30/CompassBellReflectDirect.lean) proves a third option.
Instead of writing all pairs, duplicate each sign and set the
threshold to the original length. [The same nine cells](../../hidden_tile/difference/README.md)
report an early or late pulse on either type of imbalance. On the
walk family each step selects one independent 16,560-cell block.
The first report for `00` is at 29,784, for `11` at 32,486, and
for `01` or `10` there is no report. On a general valid record the
single-bit routing pass still precedes installation.

~~~sh
python3 -m research compass_bell_reflect 00 --direct
python3 -m research compass_bell_reflect 000101 --literal --direct
~~~
