# Two switches that cost at most six ordinary ticks

Every compiled two-counter continuation admits two independent leading
switches b and c. The [same physical clock](../../../Rule30/QueueDialClickGrid.lean)
supports all four combinations. The switches contribute one and
d ordinary Rule 30 ticks respectively, with d between two and five.
A fixed listener watches site 73 continuously for five zeros.

| Switches | Generated head | Station | Future |
| --- | --- | --- | --- |
| 00 or 11 | 0 | Quiet forever | Resume the original computation |
| 01 or 10 | 1 | Reports | Discard the continuation and drain |

[Click](../../../Rule30/QueueDialClickResult.lean) listens to one generated
[Portal](../portal/README.md) command. Every report is sound.
All later halts of a resumed program are missed.

## What the switches do

Take any additional data word x and append its [Herald
blocks](../herald/README.md) after b,c. Their even weight preserves
the two-switch decision. Hold x, the program and the initial counters
fixed. The reference uses the literal eight-phase table followed by
the full X record with b and c cleared.

On a right-moving ray, let f(t) be the reference bit after t
**ordinary ticks**. Let A be the first tick at which the leading
edge reaches that ray. It is the ceiling of half the initial distance.
[Edge](../../../Rule30/QueueDialClickEdge.lean) proves that the reference
always supplies a d between 2 and 5 with

```
f(A−1) = 0     f(A) = 1     f(A+d−1) = 1     f(A+d) = 0
```

The proof checks 64 local cases covering both old edge markers,
four further arbitrary cells and two possible offsets. It uses
neither switch. The installed moving half-line starts at reference
time `A−8 + b + dc`. Every cell on this half-line, on every tick,
is an ordinary time translate of the 00 version. The western
adapters at initialization can differ.

[FirstRise](../../../Rule30/QueueDialClickRise.lean) gives four distinct
initial rows. All start low on the ray. The first rise is at
`8−b−dc`, and the cell at tick 7 already equals b XOR c. Thus
the outcome is physically available before the generated command.
The installer adds the switch delays independently and does not
ask for the logical answer.

## Where the generated contact sits

Let k be the rank of the selected generated command, P the physical
period and H = P · 2^(k+1). Take S equal to twice the Portal size
bound U. Write r for the starting reference time above and B for
the live binary tape code. In ordinary ticks the two contacts are

```
early      H (B + 4 + 2Sk) − r
capture    H (1 + 2S(k+1)) + 7
```

After H−r ticks the literal table and cleared X record are present
on the [mounted orbit](../../../Rule30/QueueDialClickMount.lean). The moving
runner then starts at the ordinary age of the actual X record.
Its [early contact](../../../Rule30/QueueDialClickEarly.lean) lies exactly
2^k periods after launch, reading the complement of the generated
head. The common capture is an odd half-turn plus seven ticks, so
it has the same value. Both observations are strictly inside
[one live command](../../../Rule30/QueueDialClickWindow.lean).

At each fixed data width all four switch choices and all data words
share the same physical period, capture tick T, gate site J and
entire half-line west of J at T. At fixed switches the early date
distinguishes all 2ⁿ choices of n data bits. The installer does not
use B or those early dates.

The listener never computes a command date. The installer still
supplies a predetermined aperture at a known rank. Toggling the
earlier cell changes the late bit, and a separate single edit at
the late contact selects either site-zero verdict. An early edit
can also disturb the adapter. A stationary reversal from the early
edit alone remains open.

## Checks

```sh
lake build Rule30.QueueDialClickResult
python3 -m research queue_dial_click
python3 -m unittest discover -s tests -p test_queue_dial_click.py
```

For payload `01` and marker `1`, literal source replay gave eight
distinct dates per switch pair at command 18,920. The common
appointment has 1,372,082 binary digits. A separate period-one
native fixture uses the real Canal adapter without a full Track
header. Its four first rises are 8, 6, 7 and 5. All reach the same
gate at tick 199. The first stationary positive ends at 38,082.
Lean covers the full construction and infinite quiet branches.
