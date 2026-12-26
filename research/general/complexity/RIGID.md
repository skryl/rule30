# How far can a disturbance reach on a rigid moving background?

Suppose that after eight Rule 30 ticks every cell has become the
original value of its eastern neighbor. Exactly **205 rows** satisfy
this equation on the whole line. They are translates of five periodic
words of lengths 1, 5, 65, 67 and 67. Spatial periodicity need not be
assumed. [Lean proves the classification and uniqueness](../../../Rule30/SuccinctWestWaves.lean).

We tested these rows as carriers for a [WestEight command](../../bobbin/relay/TWIN_GATED_WEST_EIGHT_COMMAND.md).
At turn k the contact is site −k at tick 8k. The eight input pins
start at that site and extend to its right.

* Keep the entire western half and sites 0 through 13. The contact
  [keeps its original schedule](../../../Rule30/SuccinctWestContact.lean)
  at every turn for **any** replacement at sites 14 and farther east.
* Keep three more sites. [Every pin stays unchanged](../../../Rule30/SuccinctWestCut.lean)
  forever, even between turns, taking the most recent turn as the
  origin. This also protects all sites farther west.

Both numbers are optimal over the command phases. A larger compact
input beyond these cuts cannot deliver data to these particular
receivers. This does not exclude [a western packet](../../bobbin/relay/TWIN_GATED_WEST_EIGHT_LINK.md),
a different receiver, a changed prefix, or a cycle with only a
periodic western half. In particular the [three-command selector](SUCCINCT.md)
has different hypotheses.

## Recover all five waves

Encode sites i+1 through i+16 in a 16-bit integer s, low bit first.
The output at i+8 after eight ticks must equal the initial bit at i+9.
Changing only the bit at i complements that output, since it is the
leftmost input at every step on its unique shortest path. Consequently
there is a unique way to move the window one site west.

The [enumerator](rigid.py) applies this map to all 65,536 states,
then to each successive image. After 33 steps it stabilizes on
205 states arranged in five cycles. A whole-line solution must be
present in every image, since one can start arbitrarily far east.
The [Lean calculation](../../../Rule30/SuccinctWestWaveCheck.lean)
checks all 65,536 trajectories in parallel, comparing step 33 with
steps 98 and 100. [The periodic words](../../../Rule30/SuccinctWestProfiles.lean)
then give actual two-sided solutions. Distinct phases have distinct
sixteen-bit windows.

## Protect the receiver

Read sites −9 through −1 in increasing order, low bit first. Only
eight of the ten command tokens occur, each at a single phase, all
on the two period-67 waves. The table gives sufficient prefix lengths
for each such phase. Individual entries need not be minimal.

| Command | Contact at turns | All pins continuously |
| --- | ---: | ---: |
| 0, 1, 3 | 1 | 15 |
| 2 | 2 | 17 |
| 5 | 2 | 15 |
| 7, 8 | 14 | 16 |
| 9 | 2 | 16 |

For a cut just before site m, take two copies of the preceding
67-site word. Append seven arbitrary bits. Test the 128 possible
continuations. If the last complete copy returns one site west after
eight ticks for all continuations, so does each copy farther west.
[Induction](../../../Rule30/SuccinctWestBarrier.lean) then protects
the western half at every turn. Between turns use the ordinary
one-site-per-tick light cone.

For command 5 the contact has a separate proof. A cut at zero
protects the western token. The first two bits are 1 and 0. Start
with all 64 bytes with those bits, apply the command with all
possible choices of the next seven bits, and close under repetition.
[All 72 reachable or overapproximated bytes](../../../Rule30/SuccinctWestPort.lean)
have low bit one.

## Sharp examples and independent replay

Use the period-67 integer `0x55a571b9acbbd5e16` in little-endian
order starting at site zero. This gives command 2. In a second
initial row flip site 16 alone. At tick 40, pin seven at site 2
[changes from zero to one](../../../Rule30/SuccinctWestSharp.lean).
Rotate the original wave left by three positions to obtain command 8.
Flipping site 13 alone then changes the contact at site −6 at tick
48 from zero to one. Each comparison uses two distinct starts and
no interventions.

~~~sh
make orbit_fast
python -m research.general.complexity.rigid --backend avx512
python -m research.general.complexity.rigid --backend avx2
python -m unittest tests.python.general.test_complexity_rigid
~~~

The physical replay checks a full period of each wave, the two
single-site witnesses, and changed eastern tails on every command
phase through turn 1,024. The unrestricted time and tail statements
come from the proofs.
