# A two-cell grant and an interrupted heartbeat

The [Paired](../../../Rule30/PentaTollEastStrikeGridPaired.lean) and
[Heartbeat](../../../Rule30/PentaTollEastStrikeGridHeartbeat.lean) receivers
each sample two eastern cells and keep one bit across returns.
They use different western rows. Each computes its own pickups on
one unedited Rule 30 orbit.

In slot `k` with starting tick `524288*k`, let `a` be site 168 at
offset 69,108 and `b` be site 165 at offset 69,116. The receiver
allows a grant exactly if `k % 14 = 5`, `a = 1`, and `b = 0`.
The first allowed slots are 5, 19 and 33. The saved bit starts
low, becomes high on a grant and then stays high forever.
In either installation the physical bypass forces `a = 0` in
every slot after a grant. Consequently two grants on the same
row are impossible.

## The two readouts

A detector can scan the same [18 readings at site −881](../strike_grid_fifo/README.md)
at every tick in either installation.
[Sparse.paired and Sparse.heartbeat](../../../Rule30/PentaTollEastStrikeGridSparseCycle.lean)
prove equivalence with two vertical comparisons of 4,096 bits.
Every possible accepted start is `524288*k+70515`.

* [Paired.permanent](../../../Rule30/PentaTollEastStrikeGridPaired.lean)
  gives a positive result on the slot of the grant and every
  subsequent slot. With no grant there is never a positive result.
* [Heartbeat.pulse](../../../Rule30/PentaTollEastStrikeGridHeartbeat.lean)
  gives a positive result every slot until the grant. The grant
  suppresses its own pulse and all subsequent pulses.

Thus an ongoing queue can be represented by a stream of regular
observations. An observer present at the transition can identify
the final heartbeat by one additional high at the same site
524,774 ticks after that heartbeat's start.
[Heartbeat.markBit](../../../Rule30/PentaTollEastStrikeGridHeartbeat.lean)
and [Interrupt.time](../../../Rule30/TrackLyricInterrupt.lean) give the timing.
A listener arriving after the transition can instead use a receiver
that emits on every subsequent slot. An application to a queue must
still show that a grant coincides with the intended queue event.

## How the second pickup vetoes the first

An enabled slot uses a new 426-cell western face at the original
[Duet contact](../duet/README.md). With a low stored bit it
converts the two observations into one of two existing wire messages.
A high stored bit changes the rim phase and forces the accepted message.

[Paired.gate](../../../Rule30/PentaTollEastStrikeGridPairedPin.lean) checks
all 64 exposed six-bit endings. To recover the face, the
[replay](../strike_grid_memory/penta_toll_east_strike_grid_memory.py) sets the high ten
bits to 9, then solves the remaining 416 bits from east to west.
In this coordinate system each target bit equals the corresponding
input bit XOR a function of the higher bits. The code verifies the
original ten clock pairs, every six-bit ending and the retained-state
bypass. The [installation proof](../../../Rule30/PentaTollEastStrikeGridPairedInstall.lean)
connects these finite calculations to the actual cells.

In an enabled slot a high at site 168 with its immediate eastern
neighbor low at the same tick forces the later pickup low.
[Paired.adjacent](../../../Rule30/PentaTollEastStrikeGridPaired.lean) and
[Heartbeat.adjacent](../../../Rule30/PentaTollEastStrikeGridHeartbeat.lean)
therefore give a direct sufficient local condition for a grant.
[Paired.first](../../../Rule30/PentaTollEastStrikeGridPaired.lean) also proves
agreement with the single-cell East entrance at the first allowed
pickup. Later pickups can differ because earlier western commands
feed into the orbit.

## Controls

The following small experiment uses the three consecutive commands
for phases 4, 5 and 6 directly from startup. Only initial site 9
changes between rows.

| Eastern patch | Two pickups in the enabled slot | Heartbeats |
| --- | --- | --- |
| `0000011` | `10` | `100` |
| `0100011` | `11` | `111` |

This finite control is checked by
[test_heartbeat](../../../tests/python/penta_toll_east/test_penta_toll_east_strike_grid_memory.py).
The first pickup is high on both rows. The second pickup determines
whether the next two beats disappear.

For the full period-14 installations on the common initial portion
of the fixed two-counter inputs, the
[split replay](../../track_lyric/sender/track_lyric_sender.py) gives `01` at both allowed
slots 5 and 19 on each receiver. Paired emits no reports through
slot 19. Heartbeat emits all twenty beats. These finite checks leave
long-term delivery and exclusion of unrelated contacts open.

```sh
make orbit_fast preload_fast
python -m unittest tests.python.penta_toll_east.test_penta_toll_east_strike_grid_memory -v
python -m research penta_toll_east_strike_grid_memory 0000011 --heartbeat --latch 6 --scan
python -m research track_lyric_sender --fixed-prefix 19 --memory paired
python -m research track_lyric_sender --fixed-prefix 19 --memory heartbeat
```

The six-slot command replays the full startup through phase 5.
The last two commands are much longer exact-cone checks.
