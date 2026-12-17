# A single carrier bit can bring back the stationary report

On every unequal [Bobbin depth input](../depth/README.md), the
unmodified Rule 30 column at site 2 runs quietly forever. During
a generated X append the actual moving head rank carries a 0.
On a fresh copy, set just that cell to 1 and continue by Rule 30.
**The first 00 now appears at the ordinary opportunity or at most
44 ticks later.** Equal inputs already carry a 1 at the corresponding
crossing and report at the ordinary opportunity.

Within 77 cells east of the moving head, inclusive, there is
also a two-way switch. Changing a 1 there suppresses every report.
Changing a 0 produces the first report at exactly the ordinary
opportunity. This holds at a growing number of crossings on
one execution, with each change tested separately.

## Exact ray and time

Use [Tide's generated-head rank](../tide/README.md) R=k+1.
At command k the physical tap is the rightmost distinction
between the active tape and a reading with the same tail
and a zero head. The actual generated head is 1 on both branches.
The new contact occurs later in the same five-bit append.

Write S for the comparison delay, A for its launch site and
D=S+50+572·index for the nominal detector time. Set
G=A−33−tap(R)−S. For any offset o from zero through G−156,
set m=G−o. The [crossing](../../../Rule30/QueueDialSurgeCross.lean) is at

    t = 52·(floor(m/78)−1) + visits[m mod 78].time
    T = S+33+t
    x = tap(R)+o+T = A−m+t

The [cell](../../../Rule30/QueueDialSurgeRead.lean) at tick T, site x is
high iff the source eventually empties. This includes o=0.
Every one-cell edit in this range also [breaks](../../../Rule30/QueueDialSurgeAddress.lean)
all later authentic-address parses of the moving execution.

The [table](../../../Rule30/QueueDialSurgeTable.lean) covers all 78 ray
positions using 118 layers of up to 22 bits. For each position
it certifies both a high over the passing pulse and a low on the
quiet branch. A [finite cone](../../../Rule30/QueueDialSurgePacket.lean)
then checks that changing only the quiet low gives a valid wave.
The [stationary proof](../../../Rule30/QueueDialSurgeLaunch.lean) follows
every tick before and after the edit.

| Added ticks beyond D on a changed negative | Number of residues |
| ---: | ---: |
| 0 | 32 |
| 11 | 31 |
| 22 | 8 |
| 33 | 6 |
| 44 | 1 |

## Exact two-way switches

For m mod 78 = 44 the changed low creates the ordinary return on
time. A changed high at the same phase enters a permanent
[shield](../../../Rule30/QueueDialSurgeVeto.lean). The nearest such
[switch](../../../Rule30/QueueDialSurgeSwitch.lean) takes o=(G−44) mod 78.
The two-way result at o=0 is conditional on alignment.

The [growing family](../../../Rule30/QueueDialSurgeResult.lean) also
has a formula independent of the tap. For any n ≥ 0 with
206+156n ≤ R, take

    T = S+167+52n
    x = A−66−26n

One edit here reverses the receiver outcome at D or suppresses
it forever. All these sites are inside the same active command.

## Scope and replay

The autonomous detector watches 00 at site 2 on successive ticks.
The dates and edits above specify diagnostics only. The two
input sizes still control a parallel comparison. A pulse crosses
the active generated head. A proof that an arbitrary live head
produces the pulse remains open.

    lake build Rule30.QueueDialSurgeResult
    python3 -m research queue_dial_surge
    python3 -m unittest discover -s tests -p test_queue_dial_surge.py

Python reconstructs both tables. AVX-512 replay on shortened
Depth patches checked 324 natural bits and 170 separate changes
for (0,0), (0,1), (1,0), (1,1), looking through D+50. The full
schedule and permanent quiet follow from Lean.
