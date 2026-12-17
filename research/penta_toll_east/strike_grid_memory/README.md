# A recurring Strike detector that remembers a previous pickup

[Memory.unedited](../../../Rule30/PentaTollEastStrikeGridMemory.lean) combines
a saved bit with one new eastern cell on every return. A western
instruction independently selects one of four ordered pairs for
admission and one of sixteen Boolean functions for the next saved bit.
A fifth selector mutes the slot. A sixth emits the value just written.
Together these give **96 commands**.
[Paired and Heartbeat](../strike_grid_paired/README.md) extend
the latch to two live contacts. The [physical FIFO](../strike_grid_append/README.md)
uses the stored bit to carry a generated pair for arbitrarily many removals.

One unedited Rule 30 row performs all the reads, writes and observations.
The western program can be any ultimately periodic sequence of commands.
Sites 0 to 7 start with the packet for the initial bit. An arbitrary
finite input starts at site 8 with a blank tail.

## The recurrence

Use slot `k` with start tick `B*k`, where `B = 524288`. Write `q` for
the bit stored at the start and `b` for the new bit. This receiver uses
the [Eye pickup](../../../Rule30/PentaTollEyeCard.lean), with different
coordinates from the [two-input Grid](../strike_grid/README.md).

| Offset in slot | Exact observation |
| --- | --- |
| 0 | Packet `q` at sites 0 through 7 |
| 69,193 | `b` at site 220 |
| 69,537 | Packet `i = q+2*b`, with `q` at site 5 and `b` at site 4 |
| 69,556 | Site −8 carries the programmed output |
| 70,515 | First Strike word iff the output is high |
| 183,726 | Second word for every admitted pair. Muted slots may show this word alone. |
| 524,288 | Packet `q'`, where `q'` is bit `i` of the write mask |

Selectors 0 through 3 output whether the selector equals `i`. Selector
4 always outputs zero and selector 5 outputs `q'`.
Masks 12, 10 and 6 respectively store the new bit, retain the old bit
and write XOR. The second word can occur alone. At *every* tick `t`,
the two words separated by 113,211 ticks appear together iff `t` is
the first-word tick of an admitted slot. The same equivalence holds
for two 4,096-tick traces at the single fixed sensor −881.

A separate diagnostic in [Memory.receive](../../../Rule30/PentaTollEastStrikeGridMemory.lean)
permits changing the entire eastern half-line starting at site 220 at
the pickup tick. The resulting packet, pin, launch and write use the
new value of that cell, independently of everything farther east.
The unedited theorem instantiates this with the actual row.

## Comparing pickups arbitrarily far apart

[Delay.coincidence](../../../Rule30/PentaTollEastStrikeGridDelay.lean) gives
one periodic program for each target pair `a,b` and delay `d ≥ 0`.

1. At every `j` divisible by `d+2`, mute and store the new pickup.
2. Mute and retain it through the following `d` slots, with no
   restriction on any intervening pickup.
3. In slot `j+d+1`, test for the pair `a,b`, write XOR and repeat.

The single-site detector at time `t` succeeds exactly when there is
such a `j` with `t = 524288*(j+d+1)+70515`, pickup `a` in slot `j` and
pickup `b` in slot `j+d+1`. Thus this detector can distinguish two
histories with identical final pickups. Each program has its own actual
orbit. There is no assumption that changing programs leaves the full
future pickup stream unchanged.

[Pattern.detect](../../../Rule30/PentaTollEastStrikeGridPattern.lean) generalizes
the comparison to an arbitrary nonempty finite word. Its prefix can
contain wildcard positions. On each new block, the bit is initially
true. The program retains it at a wildcard, intersects it with the
required bit test at other prefix positions, and compares it with
the fresh pickup at the last slot. That last instruction writes true
for the next block, independently of the result. The detector is exact
for consecutive nonoverlapping blocks, with the first block at slot 0.

## One authorized high can latch the alarm

[Latch.permanent](../../../Rule30/PentaTollEastStrikeGridLatch.lean) starts with
a cleared register. In slots `k % 14 = 5` the program writes and emits
`q OR b`, using mask 14. In other slots it writes and emits `q`, using
mask 10. After a single authorized high the paired alarm appears once
every slot, starting immediately. It does not require any further high
or impose any condition on later pickups.

[EastLatch.permanent](../../../Rule30/PentaTollEastStrikeGridEastLatch.lean)
uses **site 168 at offset 69,108**, the original Grid coordinates.
While waiting it sends packet 2 into the [East entrance](../overview/README.md).
That entrance returns packet 0 on a low and 2 on a high. After the
first grant, packet 3 is sent instead. Its landing is always packet 1.
Thus site 5 shows the saved bit and site 4 shows the new pickup only
while the saved bit is low. The same masks 14 and 10 work on these
three labels, with exactly the same admission law at the new site.

On the common initial portion of fixed two-counter encodings the
two receivers behave differently. The [split replay](../../track_lyric/sender/track_lyric_sender.py)
gives the following finite evidence. Both start with packet 0.

| Entrance | Pickups at slots 0 through 5 | Slot 5 |
| --- | --- | --- |
| Eye, site 220 | 100101 | false grant |
| East, site 168 | 001100 | silent |

This rules out the unguarded Eye latch on the tested encoding. The
first twenty East pickups are `00110011000000010000`, leaving
both slots 5 and 19 quiet. This gives no guarantee of subsequent
silence or delivery. An exact source still needs to exclude every unqualified
high at the enabled slots until the first intended event.

## How the state survives

For selectors 0 through 4 the [lead commands](../../../Rule30/PentaTollEastStrikeGridGate.lean) preserve
four distinct phases while sending only the selected label to phase 0.
The first eight [Strike instructions](../../../Rule30/PentaTollEastStrikeGridMemoryPath.lean)
align the four phases as `[0,1,3,2]`, after swapping the selected
label with label 3. Seven spins send that label to phase 0 for the
second launch. The last eight instructions of a 25-instruction run
implement one of sixteen maps to phases 2 and 4, after the same swap
is applied to the write table. The [return](../../../Rule30/PentaTollEastStrikeGridMemoryRoute.lean)
lands those phases at packets 1 and 0 respectively. The command lengths
and the supply consumed by each slot are independent of the input.
For selector 5 the first two commands directly compute the write mask.
Eight early instructions map its two possible outcomes to the paths
for labels 0 and 3, then the common late circuit with mask 8 stores
the result.

## Unedited examples

```sh
make orbit_fast preload_fast
python -m unittest tests.python.penta_toll_east.test_penta_toll_east_strike_grid_memory -v
python -m research penta_toll_east_strike_grid_memory 0000011 --scan
python -m research penta_toll_east_strike_grid_memory "" --scan
python -m research penta_toll_east_strike_grid_memory 0000011 --initial 1 --scan
python -m research track_lyric_sender --fixed-prefix 5 --memory release
python -m research track_lyric_sender --fixed-prefix 5 --memory east
```

The default program tests `11` in consecutive slots. The
[raw replay](penta_toll_east_strike_grid_memory.py) prepares both slots
at once and performs no interventions.

| Initial bit | East patch | Pickups | Paired alarm ticks | Final bit |
| --- | --- | --- | --- | --- |
| 0 | `0000011` | 11 | 594,803 | 0 |
| 0 | blank | 01 | none | 1 |
| 1 | `0000011` | 11 | 594,803 | 0 |

The third row also has a lone reference word in slot 0.

A separate two-slot experiment starts with the instructions for slots
5 and 6, so it tests an authorized pickup immediately followed by a
hold. With a blank eastern patch the East entrance reads `10` and
produces paired alarms at 70,515 and 594,803. With patch `0000011`
it reads `00` and produces neither. The Eye entrance with patch
`1001` repeated 500 times also reads `10` and produces both pairs.
These checks use the two indicated instructions from startup.
The fourteen-slot program has a different western row.

These are
finite numerical examples. The receiver laws cover arbitrary finite
eastern input. Encoding a desired unbounded stream of source events
in that input remains a separate problem.
