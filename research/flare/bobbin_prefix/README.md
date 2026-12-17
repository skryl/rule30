# Two prefixes decide the Flare alarm too early

The [generic Bobbin board](../bobbin/README.md) gives a correct fixed
alarm on [one X or Y record](../bobbin_single/README.md). It cannot
extend to arbitrary record strings unchanged. Two short prefixes
force opposite outcomes for **every remaining input**, even though
[each prefix retains the entire source problem](../../forward_loom_bobbin/suffix/README.md).

| Record prefix | Fixed packed cells | Receiver action | Site 2 |
| --- | --- | --- | --- |
| YY | 41 bits, `0x61fad99e78` | Permanent shield at tick 38 | Perfect oscillator forever |
| XXXXX | 50 bits, `0x1b620fad99e78` | First upper catch at tick 49 | First `00` ends at 105 + 26n |

In both rows, arbitrary additional X/Y records and the usual final
zero are allowed. The packed bits start at a = 9 + 13n, least
significant bit first. The missing leading zero of the 41-bit
prefix and any other leading zero must be kept.

## What the proof checks

[Prefix.ready](../../../Rule30/FlareBobbinPrefix.lean) reads the prefixes
directly from the installation formula. The remaining cells may
then be completely arbitrary. Starting from each prefix,
[Prefix.Preset.path](../../../Rule30/FlareBobbinPrefixPath.lean) follows
every possible continuation. It allows both neighboring eastern
bits at each tick and discards high bits as the verified interval
narrows. The known western Flare phase is preserved. At any tick
there are at most five windows on YY and three on XXXXX.

All paths have the upper resting entrance at a+13 by tick 29.
On YY the five remaining 32-bit windows at tick 38 all certify
the stationary shield. On XXXXX both remaining 26-bit windows at
tick 49 have the upper gate and upper data low. The earlier
qualified visit at 38 has its gate high. [Prefix.decided](../../../Rule30/FlareBobbinPrefixSignal.lean)
proves the exact all-time detector behavior.

[Prefix.contrast](../../../Rule30/FlareBobbinPrefixResult.lean) supplies
arbitrarily long false positives and false negatives against the
moving FIFO parser. The stronger `allTargets` conclusion lets either
forced physical behavior accompany the exhaustion problem of any
binary Bobbin tape. The theorem `early` applies to **any** proposed
site-2 sender on X/Y records. By the first reported pair of zeros
its initial past cone must already distinguish some continuation
of the observed input prefix, however long a continuation is
required. This follows from the radius-one light cone and the
existence of both source outcomes after every prefix.

These results rule out keeping the fixed packed prefixes while
trying to correct the sender only by editing the eastern tail.
They leave other encodings open.

## Replay

```sh
python3 -m research flare_bobbin_prefix
python3 -m research flare_bobbin_prefix --backend python --station 13
python3 -m unittest discover -s tests -p test_flare_bobbin_prefix.py
lake build Rule30.FlareBobbinPrefixResult
```

The replay separately checks all reachable windows and exact
Rule 30 runs for the two prefixes followed by suffixes compiled
from an empty target or the repeating target `001000`. On the
XXXXX rows the upper catch reaches the lower station at tick 75.
On YY the replay checks a finite horizon. Lean proves permanent
silence.

## Small counterexamples to step through

[Examples](../../../Rule30/FlareBobbinPrefixExamples.lean) proves both cases
on all station distances n. Each input below has a final zero.

* YYX0 reaches one zero at command 53 and empties for the first
  time at command 54. The receiver stays silent forever.
* XXXXXY0 has tape 00001000 at every command 63 + 5i. It never
  empties. Site 2 completes 00 for the first time at 105 + 26n.

The [interactive lab](https://rule30.computer/#bobbin) runs the
same initial queue through two independent simulations. The
number of source commands and the number of ordinary Rule 30
ticks are different quantities.
