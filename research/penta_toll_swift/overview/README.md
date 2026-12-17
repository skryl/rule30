# A stationary two-turn sender with three return labels

Swift fits one Triad visit into two [Toll](../../penta_toll/overview/README.md) turns. On
ordinary Rule 30 it can repeatedly read a bit from the east, update
a phase bit, emit three independently labeled bits at a single
western site, and report to the existing unclocked detector. The
western schedule and initial packet work with **every** eastern input.

[Swift.stationary](../../../Rule30/PentaTollSwiftUniversal.lean) identifies
eventual reporting with termination for the fixed two-counter
interpreter **assuming an ordered return of the actual highs**.
Finding finite eastern inputs that realize this for all instances,
with a common periodic background, remains open. The new
[base-nine addresses](../nine/README.md) reduce that task to
a specific raw copying law for a different fixed western schedule.

## One slot on the physical orbit

Write X(t,i) for site i after t steps. A slot has L = 139,074 ticks.
At its start the standard packet occupies sites 0 through 7, with
q = X(Lj,5) and b = X(Lj,4). The installation starts with q = b = 0.
The [program](../../../Rule30/PentaTollSwiftPair.lean) supplies a mode, a
toggle and a bit enabling the next pickup, all chosen in advance.

* The three outputs in slot j are X(Lj+5,−1), X(Lj+8,−1) and
  X(Lj+69,545,−1), in that order.
* The next q is q XOR (b AND toggle). If the second turn opens,
  the next b is X(L(j+1)−344,220). Otherwise the second turn uses
  the protected return and sets b to zero, keeping the phase update.
* At L(j+1) the entire western stock for the remaining program
  has been restored. This holds for arbitrarily many visits by
  [Fits.live](../../../Rule30/PentaTollSwiftRun.lean).

All three outputs vanish when b is zero. For b = 1 the table follows
from the [short headers](../../../Rule30/PentaTollSwiftKey.lean) and
[two-turn calculation](../../../Rule30/PentaTollSwiftPair.lean).

| Mode | Outputs for q = 0 | Outputs for q = 1 | Report |
| --- | --- | --- | --- |
| skip | 000 | 000 | never |
| oneLow | 001 | 000 | never |
| oneHigh | 000 | 010 | never |
| choose | 001 | 010 | never |
| triple | 111 | 111 | never |
| stop | 001 | 001 | q = 0 |

[Every start tick](../../../Rule30/PentaTollSwiftWatch.lean) is covered
by the detector proof. The spatial plate at −23,669, the temporal
word at −5,590 and its 39 taps start exactly at Lj+11,235 for
reporting slots. No second turn can trigger them.

A [repeating program](../../../Rule30/PentaTollSwiftPeriod.lean) has a finite
western installation. Put the input word at site 8 and follow it
with a fixed periodic eastern tail. In particular the sender can
use one periodic table for every instance of the fixed interpreter.

## The timing-free condition

Use the same [496,116-period labels](../../../Rule30/PentaPitchIndex.lean)
as [Eye FIFO](../../penta_toll/eye_fifo/README.md) and open every second turn.
Label each of the three outputs by its fixed position in the
[panel](../../../Rule30/PentaTollSwiftToken.lean) belonging to the current
slot's input label. This panel includes both outcomes of a phase
choice, so the labels never need to see the phase.

Let W be the encoded initial Triad word. Let A(j) list the input
labels of the highs in slots below j. Let B(k) list the output
labels of the highs among the first k taps, numbered from zero.
The hypothesis is

    For every k there exists j with A(j) = W ++ B(k).

No clocked delivery deadline appears in this condition.
[Flow.Ordered.available](../../../Rule30/PentaTollSwiftLoad.lean) proves
that A(i+1) is a prefix of W ++ B(3i). Thus any input after W has
already been sent by a strictly earlier slot. Each
[generation](../../../Rule30/PentaTollSwiftCycle.lean) spells the next one
by the Triad rules. The resulting unbounded sequence of cuts
accounts for every slot, and for every alarm.

## Why the east needs information from arbitrarily far away

Consider the three-instruction loop incX, incY, decY 0, started at
address 0 with both counters zero. It raises X by one each round.
On any solution of the timing-free condition for this input,
[backlog](../../../Rule30/PentaTollSwiftLoad.lean) identifies arbitrarily
late dates with at least 2^k outstanding labels for each k. At such
a date even another d slots with d < 2^k cannot receive all the
earlier outputs. The bound comes from the encoded counter widths
at source instruction boundaries.

The [growingMemory theorem](../../../Rule30/PentaTollSwiftFar.lean) gives
a physical test on that same input. Pick any eastern width w and
any lower bound on time. Two later slot boundaries must satisfy
all of the following.

1. The two snapshots agree at **every** site below 8+w. They have
   identical future western programs.
2. Every slot up to the first differing admission has identical
   western stock and packet. At that admission the two actual open
   pickups at site 220 differ.
3. There is a [connected path of differences](../../../Rule30/PentaTollEyeLatchTrail.lean)
   from a site at least 8+w in the snapshots to the differing
   pickup. Each step is sensitive to a predecessor in at least one
   of the two histories.

The proof uses long intervals encoding a unique central X marker
to force nonperiodicity of the incoming stream. Among 2^(8+w)+1
snapshots a program period apart, two agree on the 8+w nonnegative
cells. Permanent agreement of their input streams would give a
period. The light cone of the first discrepancy must therefore
reach past the common prefix. This rules out a predictor of the
whole future return based on a fixed eastern window and the western
state, even when the predictor is only required to work after a
transient.

A separate [single-bit diagnostic](../../../Rule30/PentaTollSwiftBit.lean)
splices the two snapshots at a variable site. At some seam at least
8+w, inverting that one site changes the later pickup. The diagnostic
uses a hybrid row. Single-bit sensitivity of either original history
would require an additional argument.

## An unedited five-slot comparison

The [raw replay](penta_toll_swift.py) uses a short fixed program for
this experiment. Its modes are oneLow, triple, skip, skip, stop.
All toggles are off and every second turn opens. The initial packet
is 01110010. Read eastern words in order from site 8 and continue
with zeros. Only site 13 differs.

| East word | Pickups 1–5 | Three western taps per slot | Alarm starts |
| --- | --- | --- | --- |
| 101001 | 00000 | 000 000 000 000 000 | none |
| 101000 | 11111 | 000 111 000 000 001 | 567531 |

The first input bit comes from the east. The three taps in slot 1
match the next three pickups individually. Slots 2 and 3 consume
silently. The last tap of slot 4 matches pickup 5. Thus the high
case has one initial input, four outgoing highs, and five arrivals
by the end of the replay. This is a finite comparison with chosen
headers. It establishes neither the universal labeling nor causal
copying of four independent bits.

For a negative control invert only site 220 at tick 138,730,
immediately after sampling it. From 101001 the five received bits
become 11111 and the plate appears. From 101000 they become 01101
and the plate disappears. In the second edit all fifteen taps are
low, yet later pickups still occur. Agreement of the two unedited
histories with the requested return values alone would miss these
spurious highs.

Repeating that same program on **one unedited row** gives a stronger
control. The previously dark row admits 11110 on pickups 6–10 and
first reports at tick 1,262,901. The bright row admits 10101 there,
with only the first report at 567,531. This directly breaks a
periodic extension of the proposed five-slot behavior. Both rows
were replayed through ten slots with the entire western supply in
place from the start.

```sh
lake build Rule30.PentaTollSwiftStationary
make orbit_fast preload_fast
python3 -B -m research penta_toll_swift --fanout 101001
python3 -B -m research penta_toll_swift --fanout 101000
python3 -B -m research penta_toll_swift --fanout 101000 --flip 0
python3 -B -m research penta_toll_swift --fanout 101001 --twice
python3 -B -m research penta_toll_swift --fanout 101000 --twice
python3 -B -m unittest discover -s tests -p 'test_penta_toll_swift*.py' -v
```

The replay checks each launch, packet, tap and candidate plate.
By default it also scans all complete temporal detector windows
within the simulated cone. The finite numerical comparisons use
the orbit executable. The Lean theorems above cover the station
identities and the conditional infinite claims.
