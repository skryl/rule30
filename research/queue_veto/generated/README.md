# A local alarm at a generated queue head

A fixed detector watches the same 187 sites on **every tick from zero**.
It first fires 72 ticks after the first wholly generated tape appears
on one branch. The companion input never fires. Both are ordinary Rule
30 runs with the same periodic exteriors and identical initial cells
outside a 15-site interval.

This theorem covers a restricted, decidable family. The number of
earlier commands is unbounded, but the encoding prepares one opportunity
from the input length. The answer on this family is determined by the
first input bit.

## Source and timing

Use cyclic tag appendants `(100, 0^300, ε)` and initial tape
`b 1 0^(3n) 1`, with `K = 3n + 3`. The last input one survives up to
the last initial pop. At command K the program is back at phase zero.

| Input bit | Tape at K | Future | Alarm |
|---|---|---|---|
| 0 | 300 zeros | Empty at K + 300 | First at T + 72 |
| 1 | 100 followed by 300 zeros | Returns to 100 every three commands from K + 303 | Never |

Here `T = 2^(K+301) − 7`. On zero, T is the **actual** Binary launch
at command K. Its unique move costs `3 · 2^K`. The raw rank K + 1 tap
occupies site 31 and reads zero. On one the same site is high at T,
and command K launches strictly later.

The simulation uses “no ones remain” as the stopping condition. At
that point the tape can only drain. The alarm therefore precedes the
physical empty tape on the positive run. The proof relates eventual
alarm to ordinary cyclic tag exhaustion in both directions.

## Construction

- Use the phase-one Canal half-line through zero, blank to its east,
  as an always-quiet reference. Locate its moving rank K + 1 tap r
  by comparing the reference with its moving frame after `2^(K+1)`
  ticks. The last `31 − r` ticks of approach align that tap with site 31.
- At T prepare the quiet [coupler](../../../Rule30/CouplerPlate.lean) at phase
  four with sites 1 through 30 equal to `0x1810d0c7` low bit first
  and site 31 high. Use the approaching reference for the east tail.
  Rewind this quiet row. For the other input replace only sites
  `31 − T − 14` through `31 − T` using seven moving-frame ticks of
  the low target. The finite patches sit between a common 533-period
  left background and a blank right background.
- At `T + 7` a moving-frame return, extended by 300 doublings,
  covers the needed interval. Inverting seven ticks identifies the
  row at T through every site from −268 east. Thereafter the low
  tap sends and the high one locks.
- The detector matches the phase-eleven Canal pattern from −170 to
  zero and `0xadb` on sites 1 through 16. Earlier reports are excluded
  first by the blank exterior and then the quiet reference. In the
  last 31 ticks before contact any match would also cause a pulse
  41 sites west 129 ticks later, contradicting the protected interval
  at that station.

A separate diagnostic changes only site 31 at T on the positive run.
This excludes every low-head Binary parse on that tick and suppresses
the alarm through T + 268. The all-time silence theorem applies to
the ordinary companion input. The diagnostic has a finite guarantee.

## Verification

The Lean entry points are [contact, simulation and correct](../../../Rule30/QueueVetoGeneratedResult.lean),
[common and rightmost](../../../Rule30/QueueVetoGeneratedCode.lean),
[ringing and forever](../../../Rule30/QueueVetoGeneratedAlarm.lean) and
[suppressed and disarmed](../../../Rule30/QueueVetoGeneratedControl.lean).

```sh
lake build Rule30.QueueVetoGeneratedControl
python3 -m unittest discover -s tests -p 'test_queue_veto_generated.py'
python3 -m research queue_veto_generated
```

The independent replay checks the source and exact integer costs,
computes reference taps, and evolves the target plates and diagnostic
on finite cones. Only the proof covers the full approach (at least
`2^304 − 7` ticks) and infinite quiet.
