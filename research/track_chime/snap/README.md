# A one-bit delay for every writer

A different encoding shrinks the [Divider](../divider/README.md)
delay from as many as 529 slots to **one bit**. The same ray
recognizes the command and cyclic phase again on every incoming
pulse. It has no permanent choice of role, phase or command.

The writer is part of a growing **auxiliary circuit**. It uses the
[Sieve](../sieve/README.md) comparison flags over an unedited
Rule 30 row, its own pulse counters and an auxiliary return wire.
The alarm reaches site zero of that circuit. Whether the binary row
itself can supply a stationary alarm is still open.

## Why one bit works

Write a queue as an octal number D, head least significant.
The high digit is 3, the low digit 5, and the empty word has value
zero. Let Q be the current head period and U the tail period, equal
to Q times eight to the power of the queue length. Input pulses
arrive at openings

```
n = (1 + D) Q + k U,    k = 0, 1, 2, ...
```

The initial divider chain skips just its first pulse, then handles
the literal input digits. To process the next head, Q becomes 8Q.
The high digit opens at 4Q modulo 8Q, so it needs 4Q more. The
low digit opens at 6Q modulo 8Q and needs 2Q more. Those two waits
are exactly one activation of the Sieve flag on their respective
rays.

| Head | Opening modulo 8Q | Local active period | Arrival label modulo 3 |
| --- | --- | --- | --- |
| High | 4Q | 4Q | 2 |
| Low | 6Q | 2Q | 1 |
| Empty, even k | Q | Q | 0 |

For a live queue, every pulse in the train has the same opening
modulo 8Q. They all expire on the same ray. The flag carries its
rank offset modulo three times the number of rules. Integer division
by three identifies the cyclic rule index. The remainder gives the
head. The initial offset depends only on the finite input width.

For each ray of the circuit, let L be the maximum appendant length
of the fixed table. Its writer state is a counter modulo 8^L and
one pending bit. The counter advances on each incoming pulse. The
following operations use the old state on each tick.

1. Forward the input if it does not expire here. Also forward any
   pending bit when the flag is active.
2. On expiry, select every low pulse. For a high with appendant a,
   select precisely those whose counter modulo 8^length(a) equals
   D(a). This both appends a and multiplies the spacing by
   8^length(a).
3. On an active tick set the pending bit to the selected expiring
   pulse, clearing it when there is none. Between active ticks hold
   the bit unchanged.
4. If the input expires with the empty label, send the alarm west
   immediately. The same ray sends it again on every even-numbered
   pulse in its train.

Post-exhaustion traffic can also raise alarms. Lean proves that each
report has a genuine empty queue at or before it. On any halting
input the alarm at site zero recurs after every finite cutoff.

## Lean checks

* [Code](../../../Rule30/TrackChimeSnapCode.lean),
  [Phase](../../../Rule30/TrackChimeSnapPhase.lean) and
  [Pulse](../../../Rule30/TrackChimeSnapPulse.lean) prove the octal identity,
  phase decoding and repeated expiry on one ray.
* [Mask](../../../Rule30/TrackChimeSnapMask.lean),
  [Layer](../../../Rule30/TrackChimeSnapLayer.lean) and
  [Load](../../../Rule30/TrackChimeSnapLoad.lean) prove the complete train
  recurrence, one-bit delay and startup.
* [Route](../../../Rule30/TrackChimeSnapRoute.lean) and
  [Result](../../../Rule30/TrackChimeSnapResult.lean) prove soundness and
  completeness for every cyclic tag table. For the fixed
  [five-phase source](../../penta/overview/README.md), `Snap.universal` and `Snap.skipped`
  give the two-counter halting equivalence with no time budget.
* [Finite](../../../Rule30/TrackChimeSnapFinite.lean) implements the finite
  writer interface. `Snap.timed`, `Snap.emitted` and `Snap.notify`
  check the state transition, output and alarm on every tick.

## Four raw replays

```sh
python -m research track_chime_snap --count 3
```

The [native runner](../../../native/track_chime_snap.cpp) uses the
[SIMD kernel](../../../native/track_chime_flags.hpp) on every ordinary tick.
The four one-rule fixtures fit in a 127-ray band for these visits.
The initial 21 divide-by-two stages are batched into one bounded
counter. A separate monitor prints first visits and then retries,
with no feedback to the circuit. Dates and ray addresses are
outputs. The [wrapper](track_chime_snap.py) calculates arrival at
zero from the measured position and time of emission, assuming
unit-speed auxiliary return.

| Initial | Appendant | Observed heads | First alarm sent | First return due | Retry due |
| --- | --- | --- | ---: | ---: | ---: |
| 1 | 0 | 1, 0, empty | 134,217,796 | 268,435,538 | |
| 1 | 1 | 1, 1, 1 | | | |
| 0 | 0 | 0, empty, empty | 16,777,271 | 33,554,501 | 100,663,365 |
| 0 | 1 | 0, empty, empty | 16,777,283 | 33,554,513 | 100,663,377 |

In the first row, the generated zero is consumed before the empty
report. In the last two rows, the second alarm comes from the same
moving ray as the first.
