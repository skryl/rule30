# Two compulsory reports from a changing NAND register

The [eight-tick register](../../quick/clock/README.md) transfers **both**
bit values indefinitely. Each transfer starts in the current word, reaches
a physical gate, and writes two copies for the next round. Two stationary
detectors distinguish the values on the same unedited Rule 30 orbit.

| Value transferred | Fixed sites | Pattern | Tick in the round | Every interval of this many ticks contains a hit |
| --- | --- | --- | ---: | ---: |
| 0 | 0 through 2 | `000` | 7 | 1208 |
| 1 | 1 through 4 | `1101` | 0 | 1160 |

Each detector tests a single row. It needs neither a clock input nor a
history of previous hits. The bounds apply from any ordinary tick, even
in the middle of a round. They are upper bounds and may be loose.

This rules out a proposed use of these detectors. Whenever the left
clock and initial three-cell condition below hold, **both** patterns
eventually occur. A compiler whose source has any nonhalting input
therefore cannot identify halting by eventual occurrence of either
pattern alone. The obstruction covers even nonperiodic, infinite eastern
tails. It leaves other detectors and combinations of reports open.

## Input and evolution

Use the left background of the eight-tick register. Sites −7 through 0
read `11010101`. Starting at −8 and moving left, repeat `1011111`.
At sites 1 through 3 use `000`, `110` or `111` in increasing site order.
All further eastern cells are free. The finite version represents these
positive sites by a natural number with site 1 at the low bit. The
standard [encoding](../../../Rule30/QuickMemory.lean) puts `11` before
the user word and follows it with zeros.

During round n, site 0 supplies `11111110` on ticks 8n through 8n+7.
The background produces these cells by ordinary Rule 30. At round
boundaries write sites 1 through 5 as `q q A B C`. The next register
bit is NAND of q and `(NOT A) AND (NOT B) AND C`. A transfer occurs when
q is one, A is zero, and either B or C is one. On those rounds the gate
copies B.

For a zero transfer the starting prefix is `11001`. The original
[alarm](../../../Rule30/QuickAlarm.lean) recognizes exactly those rounds
at offset seven. For a one transfer the starting prefix is `1101`.
That pattern identifies the round boundary by itself. Whenever site 0 is
one, the next row cannot begin with `110` at sites 1 through 3. A first
output of one would force the old sites 1 and 2 both to be zero. A
second output of one would then force old site 3 to be one, making the
third output one too.

The [physical transfer](../../quick/activity/README.md) puts B on site 2 at
offset four, produces `111` on sites −1 through 1 at offset six and
`00B` on sites 0 through 2 at offset seven, and writes B at both sites 1
and 2 at offset eight. The next gate reads this register. At every low
report, reversing only the **source** at site 4 of that round on a
comparison copy reverses the capture, the gate and both written cells.
For either value, reversing the captured copy at tick four also reverses
the gate and both written cells. The comparisons establish causality.
The original orbit runs without intervention.

For example, positive word 19 starts with `11001`. Its first five transfers
occur in rounds 0, 2, 4, 5 and 8, with values 0, 1, 1, 0 and 1. The
corresponding detector ticks are 7, 16, 32, 47 and 64.

## A finite proof for every word

The [previous bound](../../quick/activity/README.md) gave a transfer of
some value every seventeen rounds. To force a specified value, suppose a
round passes without it. We assign a rank to each possible row prefix at
each phase. At the start of a quiet round the rank is odd, at least three,
and at most 301 for a requested zero or 289 for a requested one. At the
first tick the rank falls strictly. It cannot increase on the other seven
ticks. As long as the next round is quiet too, its odd rank must have
fallen by at least two. This permits at most 150 consecutive quiet rounds
for zero and 144 for one.

To find ranks, the search starts with five eastern cells and eight phases.
It prunes prefixes that have no quiet predecessor or successor, then
extends the remaining prefixes by one cell. The last vertices disappear
at width 56 for zero and 49 for one. A second graph connects the discarded
prefixes of different lengths by every compatible one-tick image. Its
longest paths give initial ranks. Neighboring leaves can share a rank
whenever all incoming and outgoing inequalities still hold.

The proof checks the resulting trees directly. Given the known cells,
only the final output can depend on the first unknown bit. A final one
masks that bit. For a final zero the checker takes the maximum over both
extensions. Lean checks every local inequality in the kernel. The rank
argument applies to all finite words. A finite light cone transfers the
detector bound to arbitrary eastern tails.

## Proofs and replay

Import [Rule30.LampNandResult](../../../Rule30/LampNandResult.lean).
The declarations below are in `Rule30.Quick.LampNand`.

| Declaration | Guarantee |
| --- | --- |
| [reports](../../../Rule30/LampNandSignal.lean) | Both detectors are exact at every tick. |
| [decisive](../../../Rule30/LampNandCause.lean) | Every low report responds to changing the source alone. |
| [recurring](../../../Rule30/LampNandPulse.lean) | A transfer of the requested value occurs within the round bound. |
| `changed` | From any starting round n, a one transfer followed by a zero transfer occurs by n+295. The second changes the enabled register from one to zero. |
| `growing` | For a terminated finite word the rightmost one advances by eight cells per round while each value transfers repeatedly. |
| `allTails`, `obstruction` | Neither detector alone can express a nontrivial eventual-hit problem on these rows. |

[Quick.faithful](../../../Rule30/QuickMemory.lean) also ensures that at a
fixed round the entire evolving finite word determines its initial value.
The results here concern the actual changing cells near the clock. They
do not establish that the gate can retrieve data from unbounded distances.

Run from the repository root.

```sh
python3 -m research.general.lamp_nand.lamp_nand --word 19 --rounds 320
python3 -m research.general.lamp_nand.lamp_nand --check
python3 -m unittest tests.python.general.test_lamp_nand
```

The replay samples physical light cones and compares them to an independent
word update on every tick. The certificate check reads the 47,355 leaves
in [LampNandRanks](../../../Rule30/LampNandRanks.lean) and the 115,592
leaves in [LampNandHigh](../../../Rule30/LampNandHigh.lean). It validates
the embedded subtree maxima and the one-step inequalities, including both
choices of every unknown bit. The [checker interface](../../../Rule30/LampNandBudget.lean)
uses the existing verified prefix-tree operations.

For full rediscovery, run each search separately. Adding `--lean` prints
the eight tree definitions after checking equality with the stored trees.

```sh
python3 -m research.general.lamp_nand.lamp_nand --generate 0
python3 -m research.general.lamp_nand.lamp_nand --generate 1
```
