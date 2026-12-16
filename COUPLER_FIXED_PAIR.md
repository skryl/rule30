# A common launch for all four generated pairs

[FixedPair](Rule30/CouplerDartResult.lean) uses the seven-rule
[Fuse family](COPPER_FUSE.md). For each index n, all four inputs share
the initial patch endpoints, program header, launch time, collision
sites, clock phase, and possible first report time. The productive
11 input stays silent forever.

Changing a single operand leads to **exactly one changed cell on an
entire row** at a common time. These comparisons use pairs of ordinary
forward runs, with no edits during execution.

| Inputs compared | Row | Only cell that differs |
| --- | --- | --- |
| 01 and 11 | Command time T | The head tap, carrying a |
| 10 and 11 | Contact time C | The arriving second tap, carrying !b |

The same single-site results hold when the other input is zero. With
the other input one, changing that site distinguishes a reporting run
from a permanently silent run. The two *initial* patches may differ
in many cells because the encoder fits a prehistory.

## How the common geometry works

[Dart](COPPER_DART.md) finds the next rank on a cleared lane. The
distance g can depend on the head bit a. For even periods a distance
of one or two [works on both branches](Rule30/CouplerDartGap.lean).
A period-32 example gives distances three and seven for the same
eastern continuation.

Here the encoder always uses g from the a=1 branch. The upper contact
is the actual first tap in all cases. When a=1, the lower contact is
the actual second tap. When a=0, NAND already has value one for
either second input. The raw lower pin still carries !b, but the
actual second rank can be somewhere else. The
[read theorem](Rule30/CouplerDartRead.lean) shows agreement with NAND
of the actual tap readings in every case, with the second tap read
in complemented polarity. The complete moving parse has the generated
prefix a b on all four branches.

From T through C inclusive, [each physical site](Rule30/CouplerDartMix.lean)
depends on at most one operand. The two input cones have not yet
overlapped. At C the gate receives the pins with the same western
prefix on all inputs. There is a single literal NAND output site
29 cells east of the station.

| Clearance g | Contact C | NAND at site +29 | Canonical packet at station |
| --- | --- | --- | --- |
| 1 | T | C + 9 | C + 87 |
| 2 or greater | T + floor((g − 2)/2) | C + 2 | C + 74 |

The active branches emit before the next source command. The route
is long enough to report after exhaustion. The origin sees its first
01 and then breaks its 13-tick heartbeat one tick later. The
[simulation](Rule30/CouplerDartSimulation.lean) includes the actual
command parse and move test at every live step.

## Scope and checks

The encoder still targets K = 92 + 14n and uses one of two source
strides to synchronize T. General cyclic tag systems need a sender
that can wait for an unknown event while the queue keeps running.
This construction demonstrates one prepared opportunity.

Build the certificate with `lake build Rule30.CouplerDartResult`.
[Small-rank replays](coupler_fixed_pair.py) check the two whole-row
differences, the independent cones, the NAND site, the packet and
the quiet lock on shortened installations. At rank index 9 the
enabled lane has gap eight and both disabled rows have gap three.
These small cases exercise the interface separately from the
all-n proof.
