# A common launch for all four generated pairs

[FixedPair](../../../Rule30/CouplerDartResult.lean) uses the seven-rule
[Fuse family](../../copper/fuse/README.md). For each index n, all four inputs share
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

[Dart](../../copper/dart/README.md) finds the next rank on a cleared lane. The
distance g can depend on the head bit a. For even periods a distance
of one or two [works on both branches](../../../Rule30/CouplerDartGap.lean).
A period-32 example gives distances three and seven for the same
eastern continuation.

Here the encoder always uses g from the a=1 branch. The upper contact
is the actual first tap in all cases. When a=1, the lower contact is
the actual second tap. When a=0, NAND already has value one for
either second input. The raw lower pin still carries !b, but the
actual second rank can be somewhere else. The
[read theorem](../../../Rule30/CouplerDartRead.lean) shows agreement with NAND
of the actual tap readings in every case, with the second tap read
in complemented polarity. The complete moving parse has the generated
prefix a b on all four branches.

From T through C inclusive, [each physical site](../../../Rule30/CouplerDartMix.lean)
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
[simulation](../../../Rule30/CouplerDartSimulation.lean) includes the actual
command parse and move test at every live step.

## The lower signal stays within three cells

There is a stronger result on the entire interval from T to C.
Hold a fixed and compare both b values. The physical rows differ
in one contiguous block ending at the moving lower pin. Its size
is independent of the total distance.

| Ticks until contact | Odd gap | Even gap |
| --- | --- | --- |
| Even, including zero | 1 | 1 |
| Odd | 2 | 3 |

The [exact mask](../../../Rule30/CouplerDartStrip.lean) gives a simpler way
to specify all four rows at T. Begin with the 00 row. Toggle one
fixed cell for a and one to three fixed cells for b. The complete
row agrees with the original construction. This uniform four-cell
bound applies at T. Rewinding to time zero can spread the changes.

To see how the bit moves, write p = !b. These short strings end
at the lower pin, in order of increasing site. On alternate
ticks the strings change as follows.

| Gap | Even ticks remaining | Odd ticks remaining |
| --- | --- | --- |
| Odd and at least three | `0 1 p` | `1 b p` |
| Even | `0 1 0 p` | `1 b p p` |

The [local rule](../../../Rule30/CouplerDartRibbon.lean) moves these strings
east one cell per tick whenever the next two cells are low. The
leading two cells always have OR equal to one, so changing p has
no effect on any cell farther west. With a blank eastern half-line
the [same motion continues forever](../../../Rule30/CouplerDartDrift.lean),
on arbitrary common western data. For the actual generated pair
the [reverse argument](../../../Rule30/CouplerDartShield.lean) starts from
the gate prefix at C and proves this form all the way back to T.
An adjacent pair is already at contact.

## Scope and checks

The encoder still targets K = 92 + 14n and uses one of two source
strides to synchronize T. General cyclic tag systems need a sender
that can wait for an unknown event while the queue keeps running.
This construction demonstrates one prepared opportunity.

Build the certificate with `lake build Rule30.CouplerDartStrip`.
[Small-rank replays](coupler_fixed_pair.py) check the exact changed cells
at every flight tick, the independent cones, the NAND site, the packet and
the quiet lock on shortened installations. At rank index 9 the
enabled lane has gap eight and both disabled rows have gap three.
These small cases exercise the interface separately from the
all-n proof.
