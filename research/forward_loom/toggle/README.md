# A return that changes its carried bit

The [Relay](../../compass_queue/flare_relay/README.md) return can carry a second bit.
It changes on each thirteen-site crossing while the leading pulse
keeps the same speed. One physical receiver distinguishes the two
states and rejects a missing pulse. It runs on ordinary Rule 30
from a finite patch. Watch **0011 at sites −2 through 1 on every tick**.

## What the detector does

Let t = 3(m+1). Use the two Relay tapes for the cyclic program
`1,1,01` with a one marked in slot one. The positive source
`101 (101)^m 0` first marks at step t+1, on a generated bit. The
other tape `001 (101)^m 1` never marks and never empties. Both make
m+1 writes of the pair `01` by step t.

Choose independent nonnegative distances j and k. Translate the
unchanged Relay patch 143j sites east. The western strip uses just
the input length and k. It sends the same pair of zeros to sites
6 and 7 at D(k) = 189 + 209t + 286k. No comparisons, parity bits or
execution traces enter the encoding.

| Case | First 0011 |
|---|---|
| Unmarked source, any distances | Never |
| Marked source, j < k | D(j)+16 |
| Marked source, j = k even | D(j)+16 |
| Marked source, j = k odd | Never |
| Marked source, j > k | Never |

Thus j = k = 0 gives the exact source alarm. The other distances
test a separate physical filter. In particular odd ties can suppress
a genuine mark. For any fixed positive source the alarm is nonregular
on the literal finite patches. A scanner that has read the western
part for k = 2a must distinguish it from every k = 2b with b > a.
Attaching the same eastern part for j = 2b separates them. This
lower bound concerns the physical patches, not arbitrary tag tapes.

## Where the bit lives

At time t+189 the positive Relay return is at n = 8t+11j. Put
c = 8+13n. Pack ten cells starting at c with the lower site first.
The background to the west is the period-143 plate with phase 124
at c. No condition is imposed above c+9.

| State | Ten-cell value | Cell c+4 | Cell c+2 |
|---|---|---|---|
| A | 49 or 817 | 1 | 0 |
| B | 609 | 0 | 0 |

The return starts in A. In 26 ticks the packet reaches n−1 and the
state switches. Without a western command either mode gives the
first report after 16+26n ticks. Each extra eastern period adds
eleven changes of state. At a tie the western command reaches the
receiver on the same tick as the packet, after 8t+11j changes.
The western front agrees with the reference plate above its leading
difference. Each inverse tick used in preparing it costs at most
32 more sites on the left. The preparation uses only the pure plate.

## A physical selector

At coincidence on the positive source the two possibilities are
identical on **sites 4 through 11**, which read `01001000`. Site 13
is high. The receiver uses the value at site 12, which is precisely
c+4 of the arrived packet. The first two rows below include the two
zeros arriving from the west. Entries give the twelve cells 4 through 15.

| Arrival | Packed value | Site 12 | Result |
|---|---:|---|---|
| A | 0x312 | 1 | First alarm 16 ticks later |
| B | 0x612 | 0 | Permanent silence |
| Background | 0xad2 | 0 | Permanent silence |

The proof for either tag value permits **any cells above 13**.
Eight ordinary ticks suffice to rejoin the original Flare wave on
a high tag. The low tag and the no-packet profile enter the same
eleven-phase invariant. The latter can never emit a report.

Three diagnostics use separate evolutions. None is an operation
in the unedited installation.

* At a coincidence, flipping only site 12 reverses the outcome
  either way. For m = 0, an even tie at zero gives the first alarm
  at tick 832. An odd tie at one stays silent. Raising only site 12
  there yields the first alarm at tick 1118.
* Change only the promoted head at t+12 and site 48+104t+143j.
  The ordinary return would be delayed by 352 ticks. With the
  receiver present, every tie now remains silent forever.
* On the unmodified Relay orbit without this western command, raise
  only cell c+2 at a packet crossing. In A the report moves eleven
  ticks later. In B the receiver stays silent forever. The same
  intervention has these alternating consequences on 4t successive
  pairs of crossings before the single report of the original orbit.

The broad Relay prefix reader remains a passive measurement. Through
promotion the translated interval from site −134+143j eastwards
agrees with the ordinary Relay orbit. No reader, reset or timed sample
supplies a bit to the four fixed detector cells. The construction
does not compute arbitrary cyclic tag halting. Universality remains open.

## Verification

* [Mask](../../../Rule30/ForwardLoomToggleMask.lean), [Table](../../../Rule30/ForwardLoomToggleTable.lean)
  and [Toggle](../../../Rule30/ForwardLoomToggle.lean) verify the correlated
  moving profiles including all higher continuations.
* [Stop](../../../Rule30/ForwardLoomToggleStop.lean), [Delay](../../../Rule30/ForwardLoomToggleDelay.lean)
  and [Relay](../../../Rule30/ForwardLoomToggleRelay.lean) prove the two responses
  to the same diagnostic and locate every crossing.
* [Catch](../../../Rule30/ForwardLoomToggleCatch.lean), [West](../../../Rule30/ForwardLoomToggleWest.lean),
  [Receive](../../../Rule30/ForwardLoomToggleReceive.lean) and
  [Gate](../../../Rule30/ForwardLoomToggleGate.lean) construct the autonomous command,
  prove silence before contact and handle the three arrival profiles.
* [Line](../../../Rule30/ForwardLoomToggleLine.lean), [Code](../../../Rule30/ForwardLoomToggleCode.lean)
  and [Count](../../../Rule30/ForwardLoomToggleCount.lean) prove the exact criterion,
  the finite encoding and its scanner lower bound.
* [Head](../../../Rule30/ForwardLoomToggleHead.lean) and
  [Result](../../../Rule30/ForwardLoomToggleResult.lean) prove the two single-cell
  diagnostics on the actual coincident installation.

~~~sh
lake build Rule30.ForwardLoomToggleResult
make orbit_fast
python3 -m research forward_loom_toggle --count 0 --east 1 --west 1
python3 -m unittest discover -s tests -p test_forward_loom_toggle.py
~~~

The [replay](forward_loom_toggle.py) checks the actual profiles,
promoted edge and first detector word over finite cones. The
all-time exclusions follow from the Lean invariants.
