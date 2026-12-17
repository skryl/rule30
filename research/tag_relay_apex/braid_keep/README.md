# A generated Bobbin head can skip an append while keeping the older Y

Start [Braid](../braid/README.md) on the two literal high
sites, encoding `01100`. The unedited machine reaches YY at
command 20. At command 22 the queue is `10000100`. The generated
head is high and its suffix consists of two zeros and an older
Y. **Clearing site 174 at tick 404412** changes the next queue
from `00YX` to `00Y`. After the two zeros drain, the alternatives
are YX and Y. The older Y survives both choices. All later
commands use the original western tape.

There is a second intervention port, at x=179. It is high at
both the X and YY encounters. Clearing it reverses the ordinary
decision on either input.

| Encounter | Queue at the read | Normal next queue | Next queue after clearing 179 |
| --- | --- | --- | --- |
| X | 00000100 | 00Y | 00YX |
| YY | 10000100 | 00YX | 00Y |

The read occurs 51994 ticks into an encounter. With the opening
included, the first X read on the one-high input `10` occurs at
52340. The first YY read on the two-high input `11` occurs at
404412. At x=174 the bit is the actual head on each read.

The short choice returns via Y to X in 176036 ticks. The long
choice returns via YX, XX and XY to YY in 352072 ticks. These
durations measure time between the selected record boundaries.
All intervening cursor reads and transitions remain present.
The next head at 174 is the previous choice, carried through the
intervening records.

* [KeepCheck](../../../Rule30/TagRelayApexBraidKeepCheck.lean) checks the
  three changed routes, including the common western boundary.
* [Keep](../../../Rule30/TagRelayApexBraidKeep.lean) proves the retained
  suffix, both decoded next queues, and the return to Y or YX.
* [KeepRun](../../../Rule30/TagRelayApexBraidKeepRun.lean) proves variable
  timing and feedback for an arbitrary sequence of diagnostic
  edits. With no edits each of the two encounter types repeats
  on its own. Switching between them here requires an intervention.

```
python -m research tag_relay_apex_braid_keep 11 --clear 174
python -m research tag_relay_apex_braid_keep 10 --clear 179
python -m unittest discover -s tests -p test_tag_relay_apex_braid_keep.py
```
