# A quiet Solo trial rules out a later retry

The [Solo gate](../solo/README.md) can send an actual moving
bit to a fixed receiver. A high means keep the clock running. A low
triggers the westbound alarm. Can one first present a harmless high
and then retry with a low when an eight-phase program eventually halts?

**No, for this gate with its full western plate.** Once a high has
been admitted, no second Solo port can be ready anywhere on that
orbit at any other time. This includes a port moving with the queue
and a port at a different stationary site. The result also has a
finite version requiring just four extra initial guard bits, provided
the next western cell keeps its rhythm.

[Result](../../../Rule30/WatchHeadCanalSoloLockResult.lean) ·
[Phase table](../../../Rule30/WatchHeadCanalSoloLockTrace.lean) ·
[Finite bridge](../../../Rule30/WatchHeadCanalSoloLockBridge.lean)

## What is excluded

Take any ordinary Rule 30 initial row and any tick t and site J.
Suppose the row at t satisfies `Gate.Ready` with input high. This
means the 32 bits starting at J−32 equal `0x7b2ec0ce` in low-bit-first
order, J is high, and everything west of that pad is the matching
137-cell periodic background. Everything east of J is free.

* [unique](../../../Rule30/WatchHeadCanalSoloLockResult.lean) says every
  complete Ready occurrence, at every site and date, is this one.
  Equivalently, two distinct complete trials must both read low.
* No [Welcome](../welcome/README.md) admission, complete
  two-cell hit, or full westbound Steer marker can occur anywhere
  on the same orbit, **including earlier**. Any such packet would
  continue regenerating after t, contradicting the forward exclusion.
* The conclusion uses the stated western background. An isolated
  local occurrence of the pad or of two bits `01` does not meet it.
  Different media, deliberately disturbed bridges, and other
  stationary detector designs remain open. This is a limitation on
  one method for an autonomous halt signal.

## Why the conflict is global

At relative tick u compare the row against the plate shifted to
`J + 116 + 25u`. Track the first site d from the west that differs.
Its phase is `(d − J − 116 − 25u) mod 137`. The periodic western
half-line fixes this phase independently of the name or position
given to the gate. Every Ready port has phase 126, and every complete
Welcome hit has phase 71.

| Relative tick | Phase of the first difference |
|---|---|
| 0 through 4 | 126, 102, 76, 50, 26 |
| 5 through 15 | 0, 111, 87, 61, 37, 11, 122, 101, 76, 50, 26 |
| Every later block of 11 | Repeats the preceding eleven phases |

The first five rows come from a 54-bit cone. Then an eastbound marker
advances one site every eleven ticks, which preserves the phase because
`25·11−1 = 2·137`. The proof checks every intervening tick. Phase 71
is absent, and 126 never returns. See
[Exclusion](../../../Rule30/WatchHeadCanalSoloLockExclusion.lean).

## A finite gate can already block the corridor

For any S ≤ J−36, prepare only the finite plate segment from S to
J−33 and the 33-bit high gate. Allow arbitrary cells on **both** sides.
As long as S−1 follows the expected reference, S remains on that same
clock. At any tick the first discrepancy at or east of S has the phase
shown in the table, provided S−1 was correct at all earlier ticks.
If a later gate or a received hit gives the first mismatch on that
same aligned corridor, S−1 must have broken earlier.

The margin is sharp for this waveform. With an intact western clock,
the first discrepancy reaches J−35 at relative tick 11. It never
gets as far west as J−36. The bound follows the complete
[front trajectory](../../../Rule30/WatchHeadCanalSoloLockMargin.lean).

## Reproduce

```sh
make orbit_fast
python -m research watch_head_canal_solo_lock --through 2048 --suffix 11000010101
python -m unittest discover -s tests -p 'test_watch_head_canal_solo_lock.py'
lake build Rule30.WatchHeadCanalSoloLockResult
```

The replay checks the predicted first discrepancy every tick in the
finite bridge. Tests exercise all five-bit eastern suffixes, native
and scalar runs on longer suffixes, and a separate diagnostic that
disturbs the western neighbor at tick zero.
