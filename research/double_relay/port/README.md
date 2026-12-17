# A written queue returns to a stationary Rule 30 port

A fixed cycle of three instructions implements the cyclic tag appendants
**11, 01, ε** on a closed family of queues. The queue travels as one
eight-cell packet. Each return supplies the next instruction. The longest
supported word is **101**, so this gives finite storage. Extending the
handoff to an unbounded sequence of pending symbols remains open.

## Which words circulate

The queue labels in station order are ε, 1, 01, 101, 11. Each numbered
row below is one ten-command `Pent.table`. A dash denotes a state outside
the certified domain. Its unused table entry is zero.

| Phase | Appendant | ε | 1 | 01 | 101 | 11 |
|---|---|---|---|---|---|---|
| 0 | 11 | ε | 11 | 1 | — | — |
| 1 | 01 | ε | 01 | 1 | — | 101 |
| 2 | ε | ε | ε | 1 | 01 | — |

The physical command list depends only on the rotation. The source drops
the head and appends the indicated word if the head is 1. Exhaustion ends
the source computation. The physical station then keeps returning ε.

From phase 0 on input 1, successive queues are

```text
1 → 11 → 101 → 01 → 1 → 01 → 1 → …
```

At the second step **01** is written behind an older **1**. That older
symbol leaves next, then the new zero reaches the head and suppresses the
phase-0 write. The two symbols just appended have therefore reached the
station in FIFO order. `Relay.closed`, `ordinary` and `correct` check the
source steps and the equivalence between halting and an eventual empty
report for every supported initial rotation and queue.

## Cells and ticks

Ticks are relative to the start of a pass. All sites are absolute.
`Relay.Slot` is the intermediate state at tick 663. Packed words use the
least significant bit at the lowest site.

| Tick | Sites | Physical event |
|---:|---|---|
| 0 | −2, 7, 18, 27 | Five-state input |
| 533 | −248…−241 | Enter the fixed instruction |
| 663 | −308…−301 | Write one of 26, 50, 178, 238, 78 in label order |
| 1118 | beginning at −4904 | Flash recognizes the written queue |
| 6566 | −2, 7, 18, 27 | Return the queue and start the next instruction |

Flash compares five fixed contiguous words, of lengths 4450, 4439,
4444, 4440 and 4439. `Relay.events` and `Slot.events` characterize matches
**at every tick**, including the intervals between reports. A detector
needs no clock or phase input. For the orbit above `gaps` gives the exact
times of the word 1 as **39396k + 20816** and **39396k + 33948**.
Successive intervals alternate between 13132 and 26264 ticks. Every
instruction still takes 6566 ticks.

The packets for 1 and 01 are 50 and 178. They differ solely at **−301**.
That bit reaches **7** after 5903 ticks. `Slot.consumed` and `Slot.cause`
prove that changing the bit changes the following output under every
rotation. At every later station boundary all sites below −2 agree
between the two trajectories. The same unread commands operate on both.

## Two interventions in already generated data

Start from `Relay.seed`, the phase-0 cycle above. For any natural k, keep
the evolution through a generated write and reverse **one** cell at
−301. The edited row is the first row of an ordinary continuation.
The earlier history is unchanged.

* At **39396k + 20361** the switch from 1 to 01 yields the subsequent
  queues 1 and ε. `stopLaw` gives every empty report at
  **39396k + 33948 + 6566n**. The unedited orbit has none by `quiet`.
* At **39396k + 33493** the same switch delays the next occurrence of
  11. The previous 11 was at **39396k + 1118**. The next is at
  **39396k + 60212**, compared with **39396k + 40514** without the edit.
  The longer interval is 59094 ticks. All subsequent 11 reports stay
  19698 ticks later. `flashes`, `delayLaw` and `noStop` give both
  complete schedules and certify that neither orbit empties.

## A single input cell chooses the path without an intervention

`Relay.launch` prepends one fixed table with destinations (1,2,2,2,2).
The two initial rows differ only at **−2**. At tick 663 the table
generates 1 or 01, the initial queue for the selected rotation. The
detector is silent before this write. `initialChange`, `loaded`, `relay`
and `common` prove the physical link and the shared command tape.

* Rotation 0 gives all 11 reports at **7684 + 39396n** or
  **27382 + 39396n**, with no empty reports on either orbit.
* Rotation 1 gives no empty reports on the low input. On the high
  input the empty reports occur at **14250 + 6566n**.

`launchDelay`, `launchContinues`, `launchExhaustion`, `launchCorrect`
and `launchStops` cover these unedited orbits. The source starts with a
nonempty word in either case. Both encodings have a blank east exterior
and an effectively computed periodic west exterior. `budget` bounds the
combined patch and western period by 19744 + 2^39396 cells for the
three-table cycle. `launchBound` gives 26310 + 2^52528 with initialization.

## Verification and replay

Import `Rule30.DoubleRelayPortChoice`. Names above lie under
`Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay`.
The [Pent station](../../double_tape_pent/overview/README.md) and
[Flash detector](../../double_tape_pent/flash/README.md) supply the physical interface.

```sh
lake build Rule30.DoubleRelayPortChoice
make preload_fast orbit_fast
python3 -m unittest discover -s tests -p test_double_relay_port.py -v
python3 -m research double_relay_port
python3 -m research double_relay_port --edit 4
python3 -m research double_relay_port --edit 6
python3 -m research double_relay_port --count 5 --phase 1 --bit 1
```

The finite replay builds the requested commands and one more pass to cover
the western edge of the detector cone. It measures station labels, incoming
and written packets, site 7 and all fixed detector events on the physical
trajectory. The optional edit uses one-based pass numbering. Packet samples
at the edit tick show the value **before** reversal. The source comparison
runs after the measurements and never chooses the command tape.
