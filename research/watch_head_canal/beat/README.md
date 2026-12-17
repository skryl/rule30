# One Rule 30 tick per tag command

**Beat** takes the literal 36-phase [Grid Series tapes](../../compass_bell/crest_grid_series/README.md)
and changes the physical installation. The source starts at phase zero.
If the first marked command is number J, the first stationary pair
**01 at sites 0 and 1** occurs at tick J, counting both from zero.
If the source keeps writing forever without a mark, the pair never occurs.
Check every ordinary tick, including the input scan.

At every live visit to phase 15, site 1 is the actual tag head.
One tick earlier the sites 0, 1, 2 contain 00 followed by that head.
Setting site 2 to either value at that instant forces the corresponding
alarm value one tick later. This intervention is a diagnostic. The
unmodified simulation has no interventions or reader in its dynamics.

The result covers an unbounded family with a nonregular mark language.
A full Rule 30 row on a live history determines both the input and
elapsed tick uniquely. Recovering those from a whole row is a separate
mathematical statement. The alarm uses only two sites.

## What is supplied

Choose a height h, a bound n from 0 to H−1 where H = 2^h, and H−1
independent mask bits. The source is a single queue. Its raw binary
blocks encode a list of candidate indices, the bound and a clock. The
last index H−1 is a permanent sentinel. The tape is productive on every
negative instance. A one in the mask at an index i strictly below n
causes a mark unless some earlier index already did.

The existing source proof derives the following command numbers by
tracking actual writes, removals and phases. Let C = (epoch(h)−15)/36.
The encoder parses the height, the bound and **every** slot, then uses

~~~text
P(h,i) = 12 (H C + (1 + 3 H) i)
J(h,i) = 15 + 129 P(h,i)
~~~

For h positive put a physical one at site 1+J(h,i) for every enabled
index and the sentinel, with zeros elsewhere on the right. Each
disabled slot points at the sentinel again. On the left install a cutoff
T = J(h,n)−30. For the degenerate h = 0 input there are no candidates.
Use T = 21 and put the single sentinel at 52.

This places witnesses independently. Flipping a single mask bit changes
one positive site. The installation never finds the first enabled
slot or compares any slot to the threshold. It **does** use the source
family's fixed formulas for candidate times. The raw projection, spacing
and western inverse are substantial preprocessing. The theorem does
not implement the general tag append operation in local Rule 30 gates.
A finite observer of the **literal source tape** cannot give all the
answers, even after discarding any bounded number of early candidates.
This lower bound allows an external compiler, so it cannot establish
Turing universality.

## How the stationary receiver works

1. While the left cell is zero and the pair has never fired, the eastern
   blank interval shrinks by one cell per tick. Its first one travels
   left at speed one. This follows directly from the local rule on 000
   and 001, with the empty-prefix case checked separately.
2. Site 0 stays low for T ticks unless the alarm fires. The first
   request at time k < T thus creates 01 at exactly k. If all requests
   are at or after T, the program drives site 0 high for 27 ticks,
   then through 0100 and into the repeating word 111111110100.
3. The high interval forces the first six positive sites to 010101
   regardless of later arrivals. A finite invariant on seven sites
   accepts **either** next external bit on every tick. In every allowed
   state a low site 0 forces a low site 1. Closure holds forever against
   any eastern continuation, even adversarial arrivals exactly at T.
4. T is always 21 modulo 36. At times 14 and 15 modulo 36, site 0
   is low on all live histories, even after the cutoff. A preceding
   00 makes site 2 the unique input to the next value of site 1.
   This gives the head and intervention results on *all* visits to
   the marked phase, between and beyond the candidate commands.

No new drive is inserted while the automaton runs. Solve for the
left neighbor with left = next center XOR (center OR right).
Inverting four time bits takes at most 46 more cells of western
strip. Its length including site 0 is 1 + 46 ((T+31)/4).
The far western period is always 138 and the far eastern period is
one zero. The phase of each tail is indexed outward from the patch.

## Check it

~~~sh
make orbit_fast
python -m research watch_head_canal_beat 2 3 001
python -m research watch_head_canal_beat 2 2 001
python -m unittest discover -s tests -p 'test_watch_head_canal_beat.py'
lake build Rule30.WatchHeadCanalBeatUnique
~~~

| Height | Bound | Mask | First marked command and first 01 | Visits checked |
| --- | --- | --- | --- | --- |
| 1 | 1 | 1 | 24,783 | 689 |
| 1 | 0 | 1 | none | 992 |
| 2 | 3 | 011 | 212,091 | 5,892 |
| 2 | 3 | 001 | 232,215 | 6,451 |
| 2 | 2 | 001 | none | 7,012 |

The replay runs the queue in Python and uses the native runner for each
tick through 72 commands past the sentinel, checking phase-15 heads
until the first report or the end of the replay. The permanent claims
use proofs.

| Lean entry | Claim |
| --- | --- |
| [fixed](../../../Rule30/WatchHeadCanalBeatRail.lean) | Fixed western exterior |
| [checked](../../../Rule30/WatchHeadCanalBeatLoop.lean), [silent](../../../Rule30/WatchHeadCanalBeatShut.lean) | Suffix-independent closure |
| [first and muted](../../../Rule30/WatchHeadCanalBeatRequests.lean) | Unordered requests, including duplicates |
| [installed](../../../Rule30/WatchHeadCanalBeatLoad.lean) | Read the raw binary seed |
| [probe and change](../../../Rule30/WatchHeadCanalBeatHead.lean) | Candidate heads, interventions |
| [sim, everyTick and nonregular](../../../Rule30/WatchHeadCanalBeatSimulation.lean) | One tick per step, exact physical and source equivalence |
| [identifies and functional](../../../Rule30/WatchHeadCanalBeatUnique.lean) | No live history collisions |
