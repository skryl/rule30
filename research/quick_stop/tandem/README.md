# Two writes through the same stationary queue

[Tandem](../../../Rule30/QuickStopTandemResult.lean) uses a 22-tick command
and the cyclic tag table `(ε, 01)`. A fixed five-slot readout sees
the entire queue. A pair is written behind three older bits, then
a second pair arrives while the first pair is still waiting.
Both pairs pass through the same head. The first empty queue occurs
at tick 198. The sole `11101` at **site 3** ends at tick 230.

This is one finite autonomous run. Its 58 positive input sites are
`0x2c829a837aa5a8e`, least significant site first, followed by a blank
tail. It uses the [fixed western field](../free/README.md).
The controls below are separate copies for testing causality.
General input support, unbounded capacity and universality remain open.

## The unmodified run

| Tick | Queue | Operation |
| ---: | :--- | :--- |
| 0 | 01010 | Delete 0 |
| 22 | 1010 | Delete 1 and append 01 |
| 44 | 01001 | First pair occupies slots four and five |
| 66 | 1001 | Delete 1 and append 01 again |
| 88 | 00101 | Both pairs are present behind one older 0 |
| 110 | 0101 | Read the first generated 0 |
| 132 | 101 | Read the first generated 1 |
| 154 | 01 | Read the second generated 0 |
| 176 | 1 | Read the second generated 1 |
| 198 | ε | The seven-site receiver accepts operand 125 |
| 230 | | The clock breaks at site 3 |

The [readout](../../../Rule30/QuickStopTandem.lean) is fixed across all
commands. The head is one when the parity of sites 29, 35 and 45
is even. The write gate opens on a high head and even parity at
23, 26 and 29. Sites 24 and 43 are the literal fourth and fifth
queue bits. The other slots and the length are Boolean functions
of cells in the same row. The [simulator](quick_stop_tandem.py)
shows the formulas in `view`. The readout uses no command number
or lookup of a previous queue. These functions were selected for
the finite traces in this experiment.

The [earlier bound](../aperture/README.md) concerns one read every
eleven ticks in sites 1 through 23. Here a command takes two
oscillator periods and the contacts extend to site 45.

## Two independent controls

At tick 22, inverting site 26 disables just the first append.
At tick 66, inverting site 23 disables just the second. Neither
site participates in any tape bit or the length. At the instant
of each change the entire five-slot readout stays the same.
The enabled writes in these separate trials determine the results
below. No control is applied to the ordinary run.

| Enabled writes | Site 43 at 44 | Sites 29, 43 at 88 | Empty | First break |
| --- | ---: | :---: | ---: | ---: |
| Neither | 0 | 00 | 110 | 142 |
| First only | 1 | 10 | 154 | 186 |
| Second only | 0 | 01 | 154 | 186 |
| Both, ordinary run | 1 | 11 | 198 | 230 |

Site 43 first records the first decision, then the second. Site 29
retains the first decision when the second arrives. The two one-write
runs share an alarm date even though the two sites distinguish them.
The [proof](../../../Rule30/QuickStopTandemControl.lean) establishes these
observations without assuming that site 43 itself transmits the
first bit directly to site 29.

## Change one generated bit

At tick 44 or 88, the unmodified tape ends in 01 at sites 24 and 43.
In a separate copy, invert exactly one of those sites. Only the
corresponding queue bit changes in the immediate readout, with the
head and gate preserved. **Each of the four edits prevents every
future alarm.** The changed run reaches a certified permanently
ticking state by tick 297, 286, 110 or 143 respectively for
`(44,24)`, `(44,43)`, `(88,24)` and `(88,43)`.
This is a test of the physical dependency. The proof does not claim
continued cyclic tag simulation on damaged data.

## Verification

[Run](../../../Rule30/QuickStopTandemRun.lean) connects the packed checks
to ordinary Rule 30 rows. [Tape](../../../Rule30/QuickStopTandemTape.lean)
establishes the queue update and the matching source run.
[Alarm](../../../Rule30/QuickStopTandemAlarm.lean) proves the site-3 signal
for each write choice. The detector watches that single column
on every tick and has no need for the external tape readout.

```sh
lake build Rule30.QuickStopTandemResult
make orbit_fast
python -m research quick_stop_tandem --edits
python -m unittest discover -s tests -p test_quick_stop_tandem.py -v
```
