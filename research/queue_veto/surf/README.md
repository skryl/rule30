# An unbounded program word on the orbit with a bare alarm

Extend [Swell](../swell/README.md) with any finite binary word w.
The program that survives appends the encoded word, consumes every
symbol and continues with an unbounded growing queue. The detector
still just looks for **101001 at site 6** from tick zero onward.

The [combined theorem](../../../Rule30/QueueVetoSurfResult.lean) gives the same
ordinary outcomes at every payload length.

| Controls | First empty tick | First 101001 ends |
|---|---:|---:|
| 00 | 49 | 244 |
| 01 | never | never |
| 10 | 129 | 200 |
| 11 | 321 | 354 |

The limitation is sharp. All initial cells from 440 onward may vary
arbitrarily, even with an infinite tail, without changing these first
reports or the eternal silence. The [protected receiver](../../../Rule30/QueueVetoSurfTunnel.lean)
also preserves all sixteen original diagnostic verdicts. Thus the
unbounded payload changes the surviving computation but cannot decide
whether the alarm fires. Handling a later, payload-dependent halt is open.

## What runs where

The tape starts as `1`. Use cyclic appendants
`(ab, 0, 1, 11·body(w), ε, 11, 11, 11, 11, 11, 11)`.
To make the body, prefix each bit by 1 and finish with a single 0.
Replace every resulting bit c with c followed by its complement.
The resulting length is `4|w|+2`. On the live job, after n+2 commands
the tape has at least `(n+8)/11` symbols.

The [installation](../../../Rule30/QueueVetoSurfInstall.lean) keeps the Swell
board through site 439, with the same periodic western background.
The eastern bank begins at 440 and ends in blanks. Its placement
depends only on w. The [loader](../../../Rule30/QueueVetoSurfLoad.lean)
finds each rank by a finite search, compensating for the two eastern
neighbors so the rank carries the requested bit at tick one.
[All jobs have distinct initial rows](../../../Rule30/QueueVetoSurfParse.lean).

* The compact reader starts at tick one. Ranks 0, 1 and 2 use rays
  starting at 38, 36 and 35. It reads the first generated bit at
  tick 17, site 53, and the second at tick 33, site 68 or tick 65,
  site 100.
* From rank 3 on, use the rightmost difference of the **whole
  installed row** at the dyadic delay for that rank, compensating
  for eastward motion. All head and write-mask samples are physical
  on one autonomous orbit. [Lean checks](../../../Rule30/QueueVetoSurfWalk.lean)
  that the compact parser makes precisely these transitions. In the
  proof, the first three clock histories are extended mathematically
  after their last use. The parser never sees those extensions.
* On the live branch, command 3 writes the payload. Put
  `E = 8+4|w|`. The write-side sample occurs at tick `1+7·2^E`.
  The jth original input bit, numbered from zero, rides rank `8+4j`.
  Its bit at tick one, the write-side mask and the physical head
  [all agree](../../../Rule30/QueueVetoSurfPayload.lean). The latter two
  readings are separated by at least `2^E` ticks.

As in Swell, the moving parser still uses external coordinates and
timestamps. The stationary alarm uses neither.

## Native replay at the actual appointments

The one-bit payloads give two feasible complete samples of the
long return path on the live job.

| Payload | Write tick and site | Head tick and site |
|---|---:|---:|
| 0 | 28,673 at 29,128 | 1,105,921 at 1,106,376 |
| 1 | 28,673 at 29,126 | 1,101,825 at 1,102,278 |

The replay obtains all 24 moving samples through the target head
for each payload. A [diagnostic](../../../Rule30/QueueVetoSurfTap.lean)
on a separate copy toggles the site immediately after its write-side
sample and reverses the returned bit at the original appointment.
No diagnostic is part of normal operation.

```sh
make orbit_fast
python3 -m research queue_veto_surf
python3 -m unittest discover -s tests -p test_queue_veto_surf.py
lake build Rule30.QueueVetoSurfTap
```

The replay also checks the stationary traces through tick 600 for
both one-bit payloads on all sixteen control and edit combinations.
The unbounded claims use the Lean proofs.
