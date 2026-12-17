# A generated word with an unbounded return delay

Fix the cyclic tag program

    (10000, 00100, 01000, 0, 00110).

Let n = 5d + 8, d ≥ 0. Start at phase zero with n copies of
P = 10000 followed by either X = 01000 or W = 00001.

* X renews all n older records and appends Y = 00100. Each pass
  renews those records again and replaces Y by X or X by Y forever.
* W renews the same n records and appends Z = 00110. There is
  exactly one extra high in this generated word. After the queue
  returns to it the extra high appends a single zero, eventually
  draining the queue. The first empty time is **26n + 22 source
  commands**.

Both alternatives run in ordinary Rule 30. At any one size they
can start on identical periodic exteriors, differing at **site 5
only**. The generated fourth bit of Y or Z is at **site 7** at
each return while the n older records pass. Changing it once from
zero to one during any such Y pass makes the live run follow the
exhaustion branch. One stationary site then loses a high. The
detectors require no knowledge of n, input, edit or observation
date.

This is a restricted family. The repeated P records have no
independent payloads. The count and cursor are represented by
the period and position in an input-size-dependent western
control. The other state fits in nine phases. The proof gives
unbounded delay for a generated bit and repeated recycling of
a structured queue. It gives no general FIFO or universality result.

## Source and stationary return

Group five source commands into a block. Put H = n + 1.
For the W branch the exact queues on successive pass boundaries
are as follows. Concatenation is in queue order.

| Blocks | Queue |
| ---: | --- |
| 0 | Pⁿ W |
| H | Pⁿ Z |
| 2H | Pⁿ X 0 |
| 3H | Xⁿ 00010 0 |
| 4H | (00010)ⁿ 00 |
| 5H | 0^(n−3) |
| 5H + d + 1 | empty |

The last line is K = 5H + d + 1 blocks, or 5K = 26n + 22
commands. [Pass](../../../Rule30/ForwardLoomBobbinPass.lean) and
[Head](../../../Rule30/ForwardLoomBobbinHead.lean) identify the full queue
and every individual command with the repository's cyclic tag
semantics. Each block begins either with at least five symbols
or with an empty queue.

The [wire](../../../Rule30/ForwardLoomBobbinWire.lean) uses seven Holly Nine
instructions per block. Each lasts 12,287 ticks. One block takes
T = **86,009** ticks. The following three instruction lists repeat
at fixed block positions modulo H, forever, even after exhaustion.

| Position | Instructions |
| --- | --- |
| d | 5 2 3 0 3 23 16 |
| n | 5 4 3 6 6 0 4 |
| Every other | 5 1 2 23 0 0 1 |

These positions depend only on d. No daughter, branch bit or
exhaustion date enters the instructions. At ticks T k the register
returns to sites 0 through 10. Code together with k mod H decodes
the full tape. At the start of each block there is also a series of
literal single-cell contacts. The [tap positions](../../../Rule30/ForwardLoomBobbinTap.lean)
depend only on the command index and whether the block wraps.
For each individual source command in order they give the actual
head bit, append enable, then the five padded appendant digits
at distinct sites on one row. [Ready.update](../../../Rule30/ForwardLoomBobbinWrite.lean)
proves that the tail followed by the enabled word is exactly the
next queue, including skipped appends. Site −529 at tick T k + 1009
gives occupancy. These projections are timed external readings.
The contacts need no feedback from their reader. Only the packet
and propagation proofs establish what is retained for subsequent
commands.

The [optional two-instruction start](../../../Rule30/ForwardLoomBobbinLoad.lean)
uses two zeros before this loop. The X input has packet 1443 on
sites 0 through 10, low bit first. Clearing site 5 gives the W
input on the unchanged row. With this start, add 24,574 ticks
to the block dates below. No startup detector can fire.

## An all-time physical alarm

On X the sensor at **−869** is periodic from the first block,
with period TH. Neither detector ever fires. On W every departure
from the live trace is a missing high at

    T k + 1438,   k ≥ K.

The fixed simultaneous 4,580-cell detector on −4964 through −385
and the fixed 4,096-tick word at site −869 start exactly at

    T k + 952,    k ≥ K.

These are the two [Holly Nine detectors](../../../Rule30/HiddenTileHollyNineDetector.lean).
The [alarm proof](../../../Rule30/ForwardLoomBobbinAlarm.lean) quantifies
over every ordinary tick. It also characterizes starts directly
by the actual queue being empty at the block boundary. The
[one-site startup comparison](../../../Rule30/ForwardLoomBobbinLoad.lean)
includes the complete startup in the sensor and detector claims.

## One edit after an arbitrary number of passes

Take any r ≥ 0 and any 0 ≤ j ≤ n. In the live run set only site
7 high at time

    D + T (H+j),   D = T (2r H).

This is a separate causal diagnostic. The two natural input runs
have no such edit. At that time the queue is P^(n−j) Y P^j. The
changed phase represents P^(n−j) Z P^j. The affected source bit
is at zero-based index 5(n−j)+3. The [pin](../../../Rule30/ForwardLoomBobbinPin.lean)
preserves all other cells and the entire remaining western control.
[Ready.stays](../../../Rule30/ForwardLoomBobbinBreak.lean) shows that this
physical difference persists at site 7 at every later return
through j = n. [Ready.used](../../../Rule30/ForwardLoomBobbinFollow.lean)
identifies the changed head and the actual enable pulse when the
extra one reaches the front. All subsequent registers and reads
agree with the W trajectory shifted by D.

The first sensor loss is then at D + TK + 1438, and the first
detector starts at D + TK + 952. Both recur every T ticks.
[Break](../../../Rule30/ForwardLoomBobbinBreak.lean) includes edits on the
last possible return and windows crossing the edit.

## Replay

    python -m research forward_loom_bobbin x --size 4
    python -m research forward_loom_bobbin w --raw
    python -m research forward_loom_bobbin x --raw
    python -m research forward_loom_bobbin x --edit 13 --raw
    python -m research forward_loom_bobbin w --load --raw
    python -m unittest discover -s tests -p test_forward_loom_bobbin.py

Use the native preload and orbit executables for long replays.
The default d = 0 checks 47 blocks over 4,042,423 ordinary ticks
before any optional startup offset. The W run and the edit at
block 13 have a first start at 3,957,366. X stays quiet. The raw
replay checks all register visits, head and write taps, occupancy,
the spatial word at every instruction anchor, and each complete
4,096-tick block probe. The infinite all-time exclusions are
proved in Lean. The finite replay uses just the initial light
cone required by the requested observations.
