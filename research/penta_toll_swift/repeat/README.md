# Three identical arrivals, one selected by the western program

[Swift Nine](../nine/README.md) assigns one routing digit to
each slot. An external return channel can now use a simpler rule. Give
each outgoing bit k three consecutive raw pickups, at P+3k through
P+3k+2. Here P is the single fixed program period. The channel has no
trit table, header or phase state. [The new gate](../../../Rule30/PentaTollSwiftRepeat.lean)
chooses the copy to admit. For a live parent it always admits exactly
one. A cold triple admits at most one copy.

## Why a change of gate is needed

A root has final base-nine digits 2,2. Simply allowing every such slot
alongside every regular destination can admit an extra high. For
example, on the transfer program both 18 and 20 pass the older gate.
Slot 20 is a root and slot 18 uses the regular choice of parent 2.

Call an index marked if a digit with low trit 2 occurs among its last
d+1 digits. For slot j, the parent index h is floor(j/9).
The new receiver requires h to be marked. It opens just when j modulo
3 equals the usual trit of h if floor(h/9) is marked, and 2 otherwise.

* A root's parent is marked, and the grandparent is unmarked. The d
  data digits use only 0 and 1, and the next older digit is padding.
  Thus the gate opens for the root. Its parent is shut, so the extra
  opening cannot duplicate a live parent's child.
* A live parent and its own parent are both marked. Consequently every
  live tap gets exactly its prescribed destination. The gate repeats
  with the original period P.
* The [order proof](../../../Rule30/PentaTollSwiftLineQueue.lean) applies to the
  filtered stream. Only open pickups matter in the statement of
  `Echo`. The finite preload has one root per token i at period L+i,
  where L counts initial tokens.

## Checks and limits

```sh
python3 -m unittest tests.python.penta_toll_swift.test_penta_toll_swift_repeat -v
python3 -m research penta_toll_swift_repeat --visits 125
```

These tests check all transfer roots, thousands of triples, multiple
frames of the 719-state interpreter and the growing backlog example.
They use exact addresses and measured local contacts. Delayed
transport in this model is external.

The [stationary theorem](../../../Rule30/PentaTollSwiftRepeatStation.lean)
requires the raw return law on the same orbit. The detector checks all
starting ticks. Removing the return hypothesis remains open.

## Finite physical test

Use six slots with a fixed local gate for the first of three possible
arrivals. The headers are oneLow, triple, skip and three stops.
Toggle is off throughout. The first pickup is open. In the tested
window only the third of pickups 1 through 5 is also open. This
short program exercises the receiving mechanism at compressed dates.
It does not simulate the full interpreter's period.

```sh
make all
python3 - <<'PY'
from research.penta_toll_swift.repeat.penta_toll_swift_repeat import fixture
for w, flip in (("11001000", None), ("10000100", None),
                ("11001000", 0), ("11001000", 2)):
    print(fixture(w, flip=flip))
PY
```

| East at site 8 | Diagnostic flip | Pickups before edits | Admitted | Vertical alarm |
|---|---|---|---|---|
| 11001000 | none | 101110 | 101000 | 428457 |
| 10000100 | none | 000100 | 000000 | none |
| 11001000 | first | 101001 | 001000 | 428457 |
| 11001000 | third | 101110 | 100000 | none |

Both unedited runs use the same western stock. The first has three
high pickups at slots 3 through 5, of which exactly one is admitted.
The second suppresses an unrelated high. Inverting the first pickup
in the high run extinguishes the triple's three lamps, but the alarm
still fires. Consequently these matching arrivals alone do not show
that the lamps produced the three pickups. Inverting the third pickup
instead removes the alarm.

## One assisted wire and a timing-only listener

[The assisted construction](../../../Rule30/PentaTollSwiftRepeatResult.lean)
works for every CM2 table and initial configuration. The initial patch
for L encoded tokens contains 12PL bits between the fixed periodic
backgrounds. [The assignment proof](../../../Rule30/PentaTollSwiftRepeatSingle.lean)
specifies the exact assistance. Let T = 139074. For each open slot j > 0,
replace site 220 at tick Tj − 344 with the following single earlier bit.

* An input sample comes from tick 69534j − 63, site 69540j − 61.
* A held sample comes from tap k = floor((j − P)/3) for j ≥ P. Use
  site −1 at tick T floor(k/3) plus offset 5, 8 or 69545 according
  to k modulo 3. Before this delay a held sample is zero.

Both the gate and the choice of source have the same fixed period P
in slot numbers. No queue address, phase or computed answer is supplied
to the listener. Every other site update is ordinary Rule 30.
[The exact condition](../../../Rule30/PentaTollSwiftRepeatTick.lean) for
removing all assignments is equality with the natural incoming bit at
every open pickup. This remains unproved.

A stationary listener at site −5590 now needs only 33 samples per
candidate pulse. At a candidate time t check for a low bit and
[31 fixed highs](../../../Rule30/PentaTollSwiftRepeatBeat.lean) starting at
offsets 70 + probe(j) for j from 0 through 30. They recover a clock
at t = 11165 + 69537k with no false starts. The bit at relative
offset 396 is high for an ordinary pulse and low on a missing beat.
The ordinary pulses on odd turns ensure that no two consecutive
beats can be missing.

[Interval](../../../Rule30/PentaTollSwiftRepeatInterval.lean) proves that the
time between successive positive pulses is 139074 exactly when a
single beat is missing. [Timing](../../../Rule30/PentaTollSwiftRepeatTiming.lean)
proves both eventual and arbitrarily late occurrence of such a gap
iff the source halts, on the assisted film. The listener uses the
same finite test at every tick. It can start late and has no clock
origin to align.

### A limit on straight-line transmission

The input sample above lies exactly on the fastest westward ray
to site 220. For the last high input sample j > 1 the cell just to
its west is high at the sample tick. The next ordinary update masks
the sample. Even replacing the entire eastern half starting with the
sample cannot change that first possible arrival. This follows from
[the neighboring bit](../../../Rule30/PacketLightRayLast.lean) and
[the actual input coordinates](../../../Rule30/PentaTollSwiftRepeatShadow.lean).
An earlier transmission or a different encoding is still possible.

### Thirteen slots

The west uses skip, triple, eight skips and three stops. Slots 1 and
10 receive data. On the first unedited orbit below all 26 clock
pulses arrive. The other orbit differs only at site 8. It has exactly
25 positive pulses and one gap of length 139074. The double gap starts
at tick 1,332,368. The corresponding 39-tap word begins at 1,401,975.
Both orbits use the same fixed finite stretch of western supply.

| Six bits at site 8 | Natural pickups | Missing pulse starts | Double gap starts |
|---|---|---|---|
| 101001 | 0001000110000 | none | none |
| 001001 | 1100010011000 | 1401905 | 1332368 |

These are finite calibration programs. The numerical check tests
every complete clock window in the recorded column through tick
1,802,372. An independent sparse-word scan gives exactly the same
answers after a shift of 70 ticks. In separate diagnostic runs, flipping
site 220 at tick 138730 on either orbit leaves 25 pulses and gives the
same missing pulse at tick 1401905. The clock agreement by itself
does not establish causal transport or the universal return law.

```
python3 -m research penta_toll_swift_repeat_pulse --diagnostics
python3 -m research penta_toll_swift_repeat_wire
python3 -m unittest tests.python.penta_toll_swift.test_penta_toll_swift_repeat_wire -v
```

## One bit on a path determined by time

[Guard.reports](../../../Rule30/PentaTollSwiftRepeatPath.lean) replaces the
multi-cell test by one raw zero.  Write H = 139074 · 9^36 for the
fixed control period in ticks.  After the shorter protected start,
all inputs have the same negative half-row at every multiple of H.
This holds for the actual Rule 30 orbit even if a return goes wrong.

At ticks congruent to 11561 modulo 69537 read site −5590.  At
every other tick use the following guard.  Simulate only the common
negative half-row, extended arbitrarily to the right, for r = t mod H
steps.  Choose the first high in [−4H,−1−r].  Those cells depend
only on negative sites.  The choice is made in a fixed table before
the run and never depends on the program, its length, its queue or
a previous sample.  This first table is enormous.

[Guard.signal](../../../Rule30/PentaTollSwiftRepeatGuard.lean) proves there
is such a high.  A high on the first clock pulse implies a high in
the initial interval [−H,H).  Were [−3H,−H) all low, the first high
following that blank would propagate west at speed one, contradicting
restoration of the western half after H ticks.  Thus a high exists in
that far interval at tick H.  At each earlier phase its backward light
cone contains a high and lies inside the guard search interval.

[Short.pathFires](../../../Rule30/PentaTollSwiftRepeatPathBoot.lean) proves
that the zeros occur exactly 326 ticks after the spatial reports.
There is no startup exemption.  [Short.oneBit](../../../Rule30/PentaTollSwiftRepeatPathBoot.lean)
gives the two-counter interpretation under the same `Match` condition
as [the stationary result](../../../Rule30/PentaTollSwiftBootShortFixed.lean).
Establishing the physical return remains open.  This clocked observer
and the stationary detector make separate claims about the readout.


### A 69,537-tick address schedule

[Trail.allCards](../../../Rule30/PentaTollSwiftRepeatTrailPath.lean) now uses
the same path even for nonperiodic card sequences. Its position at t
depends only on r = t mod 69,537. It needs an 871-entry table and small
integer formulas. Enumerating one period gives 7,267 different sites
between −17,264 and −21. The [Python calculation](penta_toll_swift_repeat_path.py)
uses no orbit data.

| Phase r | Source of the observed bit |
|---|---|
| 0–246 | Tail of the inverse certificate, including startup |
| 247–10,087 | One of thirteen offsets within a repeating command |
| 10,088–11,234 | A 010 marker moving 46 cells in five inverse steps |
| 11,235–68,913 except 11,561 | A high selected from three neighboring rails |
| 11,561 | Site −5590, low exactly on a report |
| 68,914–69,536 | Start of the inverse certificate for the next turn |

The common block at tick 247 follows from the repeated commands.
Working back through a 010 determines cells on its west independently
of the eastern continuation. Each triple also supplies its central high.
[Trail.read](../../../Rule30/PentaTollSwiftRepeatTrail.lean) works from every
suffix of the certificate. No negative time history is assumed.
The kernel verifies the [finite witness](../../../Rule30/PentaTollSwiftRepeatTrailData.lean).
[Trail.armedReport](../../../Rule30/PentaTollSwiftRepeatTrailPath.lean) holds on
every shorter installation. Only `Trail.computer` adds the return
condition to interpret that signal as a two-counter answer.

```sh
python3 -m research penta_toll_swift_repeat_path
python3 -m unittest tests.python.penta_toll_swift.test_penta_toll_swift_repeat_path -v
```
