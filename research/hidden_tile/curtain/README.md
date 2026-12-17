# Restarting comparisons of unrestricted words

Use one fixed 171-site detector at physical sites −170 through 0.
Each query supplies an arbitrary finite word and a nonnegative
threshold. The detector fires exactly when **some word has fewer
ones than its threshold**. There is no bound on the number of
queries or their lengths. The initial row contains one finite
patch between periodic tails of periods two and 26. It evolves
by ordinary Rule 30 at every site.

[Curtain.machine](../../../Rule30/HiddenTileCurtainChain.lean) is a simulation
of the list of comparisons. A shortfall produces the first report.
Every other result, including an overshoot, exposes the entire
next installed patch without a report in between. An empty list
stays silent forever. [Curtain.correct](../../../Rule30/HiddenTileCurtainChain.lean)
proves this for any supplied list.

For signed words, count +1 for a one and −1 for a zero. Test each
nonempty word and its complement at threshold ⌈length/2⌉. At least
one test fails exactly when that signed total is nonzero.
[Curtain.detects](../../../Rule30/HiddenTileCurtainSigns.lean) proves the
test for an arbitrary list of signed words. For N total signs
the [finite patch](../../../Rule30/HiddenTileCurtainSigns.lean) uses at
most 519 + 220000N sites. Every positive input has a report
[before tick 127 + 55000N](../../../Rule30/HiddenTileCurtainReading.lean).

## What is installed

The spatial coordinates and guard choices use lengths. The lower
timing region also uses the threshold. No population, comparison
outcome or halt bit enters the installation. In signed mode the
second test receives the bitwise complement as data. All tests
are prepared before the run. This does not implement appending
new queries while the machine is running.

Let n be the query length, k its threshold and h its number of
ones. Define the following numbers.

~~~text
B = 34(n + 1)
d = 158 + 1140n + 16B
E = d + 26
P = d − 132B
T = 116B + 7140n + 1326k
A = 116B + 1156 + 7140n + 1326h
~~~

The initial pulse occupies [d, E). A quiet guard occupies [P, d).
Each sign controls one literal packet of length 8280 in the
comparison row. Numbering signs from zero, sign r occupies
[P−8280(r+1), P−8280r). [Ready.packet](../../../Rule30/HiddenTileCurtainPacket.lean)
proves this for every reached query. With a fixed continuation,
[replace](../../../Rule30/HiddenTileCurtainPacket.lean) proves a change of
one sign only replaces that slot in the exposed patch. For the
first query [independent](../../../Rule30/HiddenTileCurtainPacket.lean)
gives this for the entire initial row. Later queries live in a
western region encoded by successive inverses. The literal slots
for each later comparison are exposed by the physical handoff.

The pulse traverses the [guard](../../../Rule30/HiddenTileCurtainLine.lean)
in 116B ticks and the data in 7140n + 170h ticks. Then come 17k
ordinary middle pieces. If h < k, the first 17(h+1) middle pieces
put the pulse at [−12, 1) at tick A. There are 158 known idle sites
immediately to its west. These two parts together are the fixed
[marker](../../../Rule30/HiddenTileCurtainMark.lean), the last 158 sites
of nine copies of the ordinary tile followed by `0010101101010`.
[Linked.hit](../../../Rule30/HiddenTileCurtainCross.lean) proves this contact
and [Linked.early](../../../Rule30/HiddenTileCurtainReading.lean) excludes
every earlier hit.

For h ≥ k the upper clock supplies the same pair of bits at the
cutoff ray through tick T−1. At tick T a western alternating stripe
extends through site −2. [The two inverses](../../../Rule30/HiddenTileCurtainLoad.lean)
use this clock and the stripe as in the [initial restart](../restart/README.md).
They recover the next row west of its eastern edge. For the next
query's eastern edge E′ put m = E′ + 11. Use m = 6 for the terminal
stripe. The next comparison begins at T + G, where

~~~text
G = 10 + 9(⌊m/2⌋ + 10).
~~~

The [first report time](../../../Rule30/HiddenTileCurtainReading.lean)
is A for the first shortfall plus every preceding T + G. If D is
the sum of all T + G, the installed patch runs from −22−4D to E
exclusive for the first query. The empty list uses [−22, −5).

## A quiet guard of any length

The issue during a restart is that the incoming row itself crosses
the detector before its designated start. A finite search for
guards of a few short lengths cannot certify unrestricted words.

The guard uses the existing short and middle pieces. At every phase
of the incoming clock the two pieces [share their first six eastern
bits](../../../Rule30/HiddenTileCurtainPad.lean) and differ at the seventh.
First install B choices of these pieces. Then append the opposite
choice for each of those B pieces. The two sections together use
exactly B short and B middle pieces. Their total offset is 3B, a
multiple of 17. The first section alone spans at least 54B sites,
enough to cover every ray entering the detector during the handoff.

The installer works east to west. For the next piece, test the
short branch on the chosen suffix. Use the middle branch if the
short one would produce a premature report. This is a local
choice between two paths with the same eventual total duration.
[The greedy proof](../../../Rule30/HiddenTileCurtainGreedy.lean) uses three
facts.

1. [Backwards uniqueness](../../../Rule30/HiddenTileCurtainTrace.lean)
   makes the test independent of all as-yet unread western data.
   The first different ray stays different at each earlier tick
   by left permutivity.
2. A new report can occur only during the next 54 or 78 ticks
   traversed by the next choice. Two simultaneous reports in
   the alternatives would have to agree on the differing ray.
   Two reports separated by d ticks with 1 ≤ d ≤ 77 would have
   to agree on a suffix of the earlier marker evolved for d ticks.
   The [offset check](../../../Rule30/HiddenTileCurtainMark.lean) excludes
   each possible d. Thus [at most one branch can report](../../../Rule30/HiddenTileCurtainChoice.lean).
3. The stripe alone excludes a hit before those choices are
   needed. At the end of the first section the protected range
   covers the complete handoff. The complementary pieces, actual
   payload and later queries all lie farther west.

The [replay](hidden_tile_curtain.py) computes the same decisions
by storing the backward history of a ray in a packed integer.
At each new ray a prefix XOR reconstructs its history from the
two adjacent histories and its terminal bit. All such calculations
and the inverses are completed before observing the autonomous
trajectory.

## Replay

~~~sh
make orbit_fast hidden_tile_pin
python3 -m research hidden_tile_curtain 01
python3 -m research hidden_tile_curtain 11
python3 -m research hidden_tile_curtain --strict 0101=2 00001=2
python3 -m unittest discover -s tests -p 'test_hidden_tile_curtain.py'
~~~

The replay samples every detector tick and every complete patch at
a scheduled handoff, including the final stripe when reached.

| Input | Handoff ticks | First report |
| --- | --- | --- |
| Signed 01 | 46015, 73580 | none |
| Signed 11 | 46015 | 73283 |
| Strict 0101=2, 00001=2 | 92243 | 154089 |

The [tests](../../../tests/python/hidden_tile/test_hidden_tile_curtain.py) include an artificial
one-tick prehistory containing the full marker. This exercises
rejection of a branch that would otherwise be rare in small examples.
