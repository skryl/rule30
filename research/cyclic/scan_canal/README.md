# The FIFO scan drives a stationary queue

The [scan of (11, 00)](../scan/README.md) and the
[Canal Meter](../../watch_head_canal/meter/README.md) now run on the same Rule 30
row. For **every finite input**, the Meter drains exactly when the
source empties. If the source never empties, the stationary queue
keeps writing and rereading its pair forever. The alarm is **two
consecutive zeros at site −26**. It listens from tick zero and
needs no externally supplied dates or phases.

[Canal.correct and exactDate](../../../Rule30/CyclicScanCanalSignal.lean)
give the equivalence and exact first report. The scan emits a
single bit E, zero on halt and one on survival. [Canal.queue](../../../Rule30/CyclicScanCanalTransfer.lean)
proves that the **same bit** appears at all of these locations.

| Time | Site | Event |
| --- | ---: | --- |
| s | 41n + 31 | The scan supplies the raw input to a [Coupler](../../coupler/overview/README.md) |
| T | +5 | The stationary singleton reads its append operand |
| T + 19 | −2 | The new pair is 1E |
| T + 26 | −7 | E has become the sole remaining head |

The contact occurs after all the scan's original records have
contributed to the crossing time. For E = 0, a packet propagates
through the Canal. The stationary tape follows **1 → 10 → 0 → empty**,
reaching empty at T + 45. Its first double low ends at T + 73.
For E = 1, the Coupler locks, the queue keeps following **1 → 11 → 1**
and no double low ever occurs.

This specific program has decidable halting. The scan computes
survival by accumulating delays from the same records that hold
the generated tape. The Meter receives that one bit. The construction
does not deliver the whole variable-length word to the Meter or
repeat arbitrary cyclic-tag rounds. The Coupler is used once.

## Example and replay

```sh
make hidden_tile_pin orbit_fast
python3 -m research cyclic_scan_canal 01
python3 -m research cyclic_scan_canal 11
python3 -m research cyclic_scan_canal 11 --edit contact
python3 -m research cyclic_scan_canal 01 --edit operand
python3 -m unittest discover -s tests -p test_cyclic_scan_canal.py -v
lake build Rule30.CyclicScanCanalFIFO
```

Inputs **01** and **11** have exactly the same western installation.
The first writes 00 into the passing bank and the second writes
1100. Each generated word is present at once, then read in order
at a scan station. At tick 14510 site 141153 is 0 on the first
input and 1 on the second. After 17638 complete receiver laps,
site +5 differs at tick 458588. On 01 the new 10 pair is visible
at 458607, the zero at 458614 and the empty tape at 458633.
The first 00 at −26 ends at **458661**. On 11 the clock runs forever.

The ordinary orbit has no interventions. In a separate trial,
[intervention](../../../Rule30/CyclicScanCanalSignal.lean) flips the contact
cell once at tick s in the already reached row. This reverses the
all-time outcome in **both directions**, preserving the first
positive date. On a positive trial, restoring site +5 to one at T
instead keeps the receiver active forever. On any negative trial,
either the append operand or the stored second letter on **any**
chosen lap can be lowered to release the queue. See [release and
active](../../../Rule30/CyclicScanCanalTransfer.lean).

The [replay](cyclic_scan_canal.py) samples a single exact cone,
including every alarm tick, the operand and queue on every lap,
the raw contact and panel, and all pending and arriving letters.
The source calculation checks those values after the replay.
[Tests](../../../tests/python/cyclic/test_cyclic_scan_canal.py) include direct Python
evolution and accelerated whole-cone trials. Permanent conclusions
are Lean proofs.

## Layout and timing

For m input pairs rounded up and any nonnegative extension r, use

```text
s = 213 + 14297m
n = (s mod 34) + 8 floor(s/34) + 8 + 26r
T = s + 72 + 129(n − 1) + 117
```

T is divisible by 26. Increasing r by one gives 129 further laps.
[Canal.code](../../../Rule30/CyclicScanCanalCode.lean) starts the finite
patch at site 42. The exterior periods are 533 and 26. At fixed
m and r the entire inverse is independent of the input data.
[Canal.fifo](../../../Rule30/CyclicScanCanalFIFO.lean) identifies the pending
and subsequent generated tapes inside this orbit. Relative to
[the original scan](../scan/README.md), the record positions and FIFO
station are translated by 41n + 31 − 147 sites. This translation
depends on length and stays constant during the run. All Meter
sites are fixed across inputs.

After the last record, two ordinary middle pieces lead to the
[scan contact](../../../Rule30/CyclicScanGate.lean). The two rays ending
at 41n + 30 and 41n + 31 present an input-independent period-17
clock until tick s. At that tick they read **0,E**. A
[general inverse](../../../Rule30/CyclicScanCanalLoad.lean) can expose
arbitrary material to their west. The last bit of the 30-bit
Coupler stock is zero, so the scan's zero guard completes the
stock without disturbing E. A separate [stationary register
attachment](../../../Rule30/CyclicScanGateWrite.lean) consumes the same
interface in two successive Boolean gates and has its own fixed
all-tick detector.

## Why no earlier pulse spoils the receiver

The [inverse argument](../../../Rule30/CyclicScanCanal.lean) reconstructs
a previous row of Canal material starting with an arbitrary
adjacent pair. The [17-step check](../../../Rule30/CyclicScanCanalGroup.lean)
uses at most 158 sites in all. Moving six more sites west returns
to phase 4, four links away. Each remaining single predecessor
step can conservatively cost a full link. For every prefix of
the scan this leaves the site-41 station and everything to its
west in the required phase. [Room.protected](../../../Rule30/CyclicScanCanalRoute.lean)
proves this for the complete interval before contact. The same
file proves the positive and quiet routes after contact. Thus
the queue is already running during the entire computation.
