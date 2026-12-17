# Why adding a ninth label directly to Holly fails

[Holly.Home](../../hidden_tile/holly_home/README.md) uses eight of nine phases
to return a three-bit register to fixed sites. The omitted phase
is 0. Two short [Python checks](../../../tests/python/two/test_two_nine_holly.py) locate
collisions in an attempted extension with the same timings and patches.

* **Launch.** Take phase 0 or phase 6 with blank eastern continuation.
  Apply the 25 existing commands, 640 spacer ticks, then the original
  29-site patch and period-101 background. At tick 227 after the spacer,
  each row differs from that background at exactly site −255 in the
  moving interval [−732, −254]. That is the launch signature of
  label 4. A decoder using just this first defect cannot distinguish
  the two examples.
* **Reception.** Keep the 426-cell face, the contact rule at tick 9m
  and the 24-bit read at tick 314. At each contact use the specified
  prefix and retain the undisturbed stock farther east. The first
  eight results agree with Holly's message table. Both m = 7 and
  m = 8 give 11652041. This collision rules out a ninth distinct
  message under the arbitrary eastern continuation allowed by the
  receiver interface. The checks use separate contact examples and
  make no claim about which eastern tails a complete launcher can supply.

These finite checks concern the direct extension only. They leave
open different patches, timings and wider reads. The
[nine-state moving register](../nine/README.md) still needs a separate
return construction. Exploratory searches for a new face are
unverified. In particular, nine different words seen on a single
chosen eastern continuation can lose their distinguishing bits when
the guaranteed prefix length is computed. Any new candidate needs
an independent check such as [Edge](../../../Rule30/HiddenTileHollyEdge.lean)
on all nine paths.

```sh
python3 -m unittest discover -s tests -p test_two_nine_holly.py -v
```
