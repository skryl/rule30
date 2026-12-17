# Two post-fault bits at one fixed site

A single column, **site −871**, distinguishes every genuine Apex flag
from all 15 other launches. It also reports which of three things
happened to the packet after its emission.

| Outcome | Site −871 at offsets 2075, 2076 |
| --- | --- |
| Ordinary, including phase six | `10` |
| Intact `0110` | `01` |
| First one cleared to give `0010` | `11` |
| Both ones cleared to give `0000` | `00` |

The optional edit occurs at 2066 on −876 or on both −876 and −875.
The two samples are nine and ten ordinary Rule 30 steps later. Both
lie inside the forward cones of the edited cells. They distinguish a
completely erased genuine packet from an ordinary `0000`, even though
the standard [Guardian](../guardian/README.md) sensor at −884
stays quiet on both.

## Synchronization on the same column

At every candidate start require highs on −871 at offsets

```
0  437  851  1265  1680  1900  2283  2288  2289  2292
```

also checking the long beacon's `m` high positions shifted by 2138.
Then classify using the two status bits above, rejecting `10`.

The four highs from 2283 through 2292 force the correct phase of the
period-101 stock once it has recovered. A positive shift divisible by
101 either lands in the blank interval 22 through 436 or makes the two
status samples equal ordinary stock `10`. Near the end of a turn the
probe spacing forces a high into the next blank interval. These checks
are all on the same site. There is no input clock.

[Early samples](../../../Rule30/TagRelayApexSoloTicks.lean) and
[recovery](../../../Rule30/TagRelayApexSoloLane.lean) are proved for an arbitrary
Apex receiver with installation distance at least 148, including all
sixteen register labels. [Solo.frame](../../../Rule30/TagRelayApexSolo.lean)
turns the physical observation into an interval certificate.
`Solo.exactly` proves the only possible signal is at the visit start
on label 5. `Solo.diagnosis` also identifies the actual fault.
For observed prefix ending at offset `d` and period `L`, the sufficient
bounds are

- `2292 ≤ d`,
- `2138 + 395 m + 29 ≤ d + 1`,
- `L + 2291 ≤ d + 2138 + 395 m`.

The Guardian replay uses `m = 9`, so it checks 21 samples in all.
As with [Rescue](../rescue/README.md), a start time describes
the beginning of the matching window. Confirmation requires the
later probes. The classification covers the two specified fault
patterns and an intact launch. It assumes the surrounding wave and
the observer itself have not suffered other interventions.

```sh
lake build Rule30.TagRelayApexSolo
python3 -m research tag_relay_apex_solo 1 --steps 6 --blank 0 1 2 3 --nick 4
python3 -m unittest discover -s tests -p 'test_tag_relay_apex_solo.py'
```

The mixed example recovers a complete loss at 51366, a partial loss at
68488 and an intact packet at 85610. Tests include attempts to clear
ordinary phases, complete loss of every flag and arbitrary right tails.
