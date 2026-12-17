# When does a single bit force a clock break?

Choose a site a ≥ 13. Install the [Flare background](../../compass_queue/flare/README.md)
at every site strictly west of a, using bit 38 + j at site j, modulo 143.
Invert its bit at a. Let the rest of the row be arbitrary. Watch site 2
for two consecutive zeros, starting at tick zero.

**Exactly 48 positions per spatial period of 143 force the same first
report for all eastern continuations.** In each of the other 95 positions,
two installations that differ only at the next site a + 1 give different
answers by the time of the earlier report. Lean verifies both directions
in [First.exact_range](../../../Rule30/FlareFirstRange.lean).

## Three physical tests

| First change a | Phase (38+a) mod 143 | Bits from a toward the east | First 00 at site 2, ending tick |
| ---: | ---: | --- | --- |
| 13 | 51 | `0` followed by anything | 28 |
| 63 | 101 | `100100` followed by 38 zeros, then anything | 149 |
| 63 | 101 | `110100` followed by 38 zeros, then anything | Absent through 159 |
| 597 | 63 | `0` followed by anything | 1,194 |

The two rows at 63 have identical cells everywhere except site 64 if the
same continuation is chosen. A missed report through 159 still allows
one at 160 or later. The distance 597 appears in [Drift](../../compass_queue/flare_drift/README.md).

## Why there are two cases

For each phase start with all 16 five-cell prefixes whose leading bit
differs from the background. Advance them under Rule 30. Every time a
new eastern cell can matter, admit both values. Follow the western
boundary of the possible changes. When all prefixes enter one of the
[26 travelling wave states](../../../Rule30/CompassQueueFlareWave.lean), that
wave reaches the receiver at a known time. The [verification](../../../Rule30/FlareFirstWave.lean)
checks every branch. A search timeout would give no evidence about
the remaining phases.

* For [48 phases](../../../Rule30/FlareFirstPaths.lean), all choices join a wave
  after at most 18 ticks. Read z from the first number of the corresponding
  entry in `paths`. The first spatial `0011` at sites −2 through 1
  occurs at tick 2a + z, with −6 ≤ z ≤ 5. The first `00` at site 2 ends
  one tick earlier. This is exactly the [first missing high](../../compass_queue/flare_heartbeat/README.md).
* For [95 phases](../../../Rule30/FlareFirstExamples.lean), the certificate gives
  a six-bit word in increasing site order, low bit first. Append 38
  zeros. Toggle only the second bit to get its partner. A
  [moving 44-cell window](../../../Rule30/FlareFirstCone.lean) suffices to check
  both. At the same tick and position, the first row admits a wave
  while the second shows the armed contact `0001`. A new release
  takes at least eleven ticks. [First.neighbor](../../../Rule30/FlareFirstRange.lean)
  proves the timing gap for every common continuation.

Moving the installation 143 sites farther east adds exactly 286 ticks
to a first report. The [translation proof](../../../Rule30/FlareFirstRange.lean)
covers the nearest sites too. The lower limit 13 leaves the existing
armed contact at sites 9 through 12 intact.

## Use in the halt search

A sender can use a guaranteed position if a first change should commit
a report despite noise behind it. At such a position no computation
farther east can cancel or delay the report. A design that still needs
a veto must preserve the western prefix and use a position where a
second cell can matter. The proof concerns the first departure from
this particular medium. It gives no test that a cyclic tag program
has halted and no source of an authentic departure.

```sh
make orbit_fast
python -m research flare_first 597 --tail 1011001
python -m research flare_first 63 --tail 00101
python -m research flare_first --certificates
python -m unittest discover -s tests -p test_flare_first.py
lake build Rule30.FlareFirstRange
```
