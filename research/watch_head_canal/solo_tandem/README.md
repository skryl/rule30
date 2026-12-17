# Two genuine timing choices inside one Track command

One [eight-phase Track](../../track/singleton/README.md) command supplies adjacent
moving pairs `b0` and `b1` at two ordered times, on **each** installed
row. The first cell b is the complement of a generated queue head.
The second cell selects the latency of a 78-cell sender. A zero in
the first cell sends a packet. A one locks the station forever.

On an infinite control, the moving pair that would have sent a packet
occurs **at least 2³³ times after lock and before the next command**.
Site zero never alarms. These later pairs are on the same speed-one
rays, no longer at the physical port. This is permanent protection
after a selected reading. Reopening a port for an unknown future tag
command while rejecting those copies remains open.

## Which command

Use the [Sync family](../../track/sync/README.md), with payload `00100`, height
h ≥ 0 and input length N = 5·2ʰ. Require zeros at positions 0 and
4·2ʰ. Write b for the letter at position 2·2ʰ. Count from zero.
All remaining positions are free.

| b | Generated tape at command k = 40N − 20 | Event |
|---|---|---|
| 0 | `10000000` | First exhaustion at 40N |
| 1 | `001000000000` followed by X(`00100`) | Runs forever |

This uses the original singleton timing with fixed strobe P = 2⁹⁶.
The rank is r = 3k+61. Put H = P·2ʳ ordinary ticks. The two contacts
are strictly later than the opening and strictly earlier than the
next command. Their offsets from the opening depend only on the base
clock, k and the selected neighbor c. The opening date itself depends
on the input.

## What is physical

The installer chooses c before execution. At the corresponding tick
T, the plate is west of J and the next 78 cells starting at J form
`0x4923bbb97f0ea9c7f2a` with the low bit on the left. The two cells
at J+78 and J+79 already belong to the moving Track source. The whole
eastern half-plane in the moving frame is preserved at all times.
Both dates survive, including the unselected one.

| Pair at T | At T | At T+66 | At T+77 | At T+88 |
|---|---|---|---|---|
| 00 | B000 | Active | B001 | Launched |
| 01 | B000 | Active | A | B001 |
| 10 or 11 | B000 | Permanent lock | Locked | Locked |

B001 sends eleven ticks later. The detector checks site zero for a
disagreement with its value 137 ticks earlier. For each c and every
allowed input, the alarm occurs iff the program halts. With the late
installation c = 1, the clock keeps its prescribed rhythm through the
earlier contact, even on a halting input. In either installation, a
nonhalting input produces `0c` at every time T + (2m+1)H on the two
moving rays. For every m < 2³³ this is still within the command.
The control remains quiet for all time.

These are two ways to install one selected command, using one raw
head and a timing cell. Neither c nor the second reading supplies
another tag command. The installation still schedules k, computes
its opening time, and prepares a finite western adapter. The program
family has a known decision command. No general autonomous halt claim
follows.

## Finding the two pairs

The age of the generated tape differs from a reference age by a full
number of periods on the infinite branch and by an additional half
period on the halting branch. The target cell complements after H.
Its neighbor repeats after H. Thus it suffices to find `10` and `11`
on the reference. No input or source simulation is used in that search.

* For a low neighbor find two equal successive samples on the target
  ray. Rule 30 forces both cells immediately to its east low.
* For a high neighbor find a change. One of the next two eastern cells
  must be high. If the nearer is low, it becomes high one tick later.
* Advance by H when necessary to make the target high. The neighbor
  does not change on this advance.

A single bisection finds the required equality or change. For equality
first XOR the waveform with index parity. H is even, so opposite
endpoints remain opposite. The cost is 96+r bisections, with potentially
enormous cost per waveform evaluation. Start the first search one
tick after the reference and the second at 1+3H. Both answers fit
within 6H. The command lasts more than 2³⁵H ticks.

## Proof and replay

[Result](../../../Rule30/WatchHeadCanalSoloTandemResult.lean) contains
`Selected.bothDates`, `ages`, `alarm`, `rejected` and `occurs`.
[Board](../../../Rule30/WatchHeadCanalSoloTandemBoard.lean) retains every
command probe, a fixed periodic western exterior and a blank east.
[Search](../../../Rule30/WatchHeadCanalSoloTandemSearch.lean) constructs the
offsets. [Gate](../../../Rule30/WatchHeadCanalSoloTandemGate.lean) verifies
all four local profiles for every further eastern continuation.

```sh
lake build Rule30.WatchHeadCanalSoloTandemResult
make orbit_fast
python3 -m research watch_head_canal_solo_tandem
python3 -m unittest discover -s tests -p 'test_watch_head_canal_solo_tandem.py'
```

The full-size check uses exact source steps and age arithmetic.
A separate rank-four clock without the Track header runs the physical
installer, both moving visits, the stationary alarm and a later false
copy. Its visits occur at ticks 16 and 63. The two positive installations
break the site-zero clock at ticks 4370 and 15479. Controls instead
present the misleading pairs `00` at tick 128 or `01` at tick 175.
The executable checks finite traces. Lean proves permanent silence.
