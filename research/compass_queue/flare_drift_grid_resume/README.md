# One change to the displayed bit can advance or delay the alarm

The [two-pin grid](../flare_drift_grid_both/README.md) displays
its first low at **site 2+429q** on command j, tick D(j) = 1194+858j.
On the marked input q = L−j is the distance to exhaustion. An unmarked
input has no such low. Site 2 is checked for two consecutive zeros at
**every tick**, starting at zero.

A diagnostic reverses one physical cell on that very row, then lets
ordinary Rule 30 run. The changed row is included in the observation.
These are the exact first alarm times, with unrestricted later requests
allowed behind the first signal.

| Original | Flip at D(j) | First 00 at site 2 |
| --- | --- | --- |
| Quiet forever | High at 2+429q, any q | D(j+q) |
| First alarm D(L) | High at 2+429q, j+q < L | D(j+q) |
| First alarm D(L) | First low at 2+429q, j+q = L | D(L)+11 |

The last case works even at q = 0, when the changed cell **is** the
receiver. A change to the first low delays the event by one period of
the background clock. It does not permanently silence it.

## Start from an entirely generated queue

Use the forever live orbit with m+1 ordinary pairs 01 and cyclic
appendants **(0, 01)**. Choose any command-grid tick D(j). Set one
of its high cells low, with q = 3m+1+2i or 3m+4+2i for 0 ≤ i ≤ m.
The corresponding **short or long computation** starts at the first
queue made solely of generated letters. The old input of that
computation would have contained 10 or 11 in place of 01 at index i.

| Diagnostic on 010101 | Tick | Flip site | Immediately visible | Two commands later | First 00 |
| --- | ---: | ---: | --- | --- | ---: |
| Short | 6,342 | 3,863 | 01001 | 00101 | 14,064 |
| Long | 6,342 | 5,150 | 0100101 | 0010101 | 16,638 |

The restart time and site are supplied from outside. The theorem
concerns the suffix from that restart. In particular the preceding
orbit need not have contained the marked input. The delay experiment
in the last row of the first table only asserts a clock change.

```sh
python3 -m research compass_queue_flare_drift_grid_resume 2 1 10 6
python3 -m research compass_queue_flare_drift_grid_resume 2 1 11 6
```

For the other direction, `change("011001", 6, 9)` in the
[replay module](compass_queue_flare_drift_grid_resume.py) delays
14,064 to 14,075. `change("011101", 6, 9)` advances 16,638 to
14,064. [Tests](../../../tests/python/compass_queue/test_compass_queue_flare_drift_grid_resume.py)
cover both boundaries, both phases and the empty command.

## Proof and physical readout

[GridDetail](../../../Rule30/CompassQueueFlareDriftGridDetail.lean) propagates
the exact allowed ten-bit prefixes through 17 steps with both possible
new eastern bits. [GridBend](../../../Rule30/CompassQueueFlareDriftGridBend.lean)
checks the one-bit edit of a low. Three ticks later the new wave is
in the class eleven ticks behind the old one.
[GridEffect](../../../Rule30/CompassQueueFlareDriftGridEffect.lean) accounts
for all intervening ticks, including the near case.

For an edited high [GridAdd](../../../Rule30/CompassQueueFlareDriftGridAdd.lean)
proves arrival and [GridRestore](../../../Rule30/CompassQueueFlareDriftGridRestore.lean)
recovers the full ten-bit pulse after 35 ticks. The newly changed
row uses a flag at site 4+429q. The **AND** of this flag with the old
phase site 6+429q gives phase zero at restart and the correct phase
on every following pulse. [GridRestart](../../../Rule30/CompassQueueFlareDriftGridRestart.lean)
uses this single formula for the ordinary and diagnostic readings.
[GridResume](../../../Rule30/CompassQueueFlareDriftGridResume.lean) gives the
whole tape at every subsequent 858-tick command from any even source
step through exhaustion. In particular `rewriteGenerated` proves
the three queue readings in the example and the first-empty alignment.

The method still uses a compressed distance and a width-dependent
external tape display. Finding a generated signal that chooses or writes
such a contact autonomously is a separate problem.
