# Two generated payload lengths alternate forever

The same stationary Rule 30 port returns **WV** and **V** in alternating
rounds. The choice comes from the head of a pair written by the preceding
round. Both inputs stay live on fixed periodic backgrounds. Reversing one
generated head exchanges the two schedules forever. A separate one-cell
test causes exhaustion with the same commands.

A [second physical encoding](../beacon/README.md) marks the end
of each returned payload at a single fixed column for this whole family.

## Source program

Choose nonempty binary W and V of lengths m and n. Require V to end in 1
and the n-th bit of WV, counting from one, to be 0. These two conditions
give opposite decisions when the short word reaches its final bit.
Arbitrarily large m and n work, for example W = 0^m and V = 0^(n−1)1.

Use a cyclic tag program of period P = m + n + 2. Starting with [b,1],
the appendants at the zero-based phases are

| Phase | Appendant |
|---:|---|
| 0 | W |
| 1 | V |
| n + 1 | 0^m 11 |
| P − 1 | 01 |
| Every other phase | ε |

At phase 0 a high b writes W behind the waiting 1. Phase 1 consumes that
older 1 and writes V. The branches then diverge.

* **Long** returns WV. At phase n + 1 it reads 0 and suppresses the
  padding. The final phase receives the singleton 1 and writes 01.
* **Short** returns V. At phase n + 1 its last 1 writes 0^m 11. The next m
  phases consume all the zeros, leaving 11. The last zero suppresses
  the final write.

The following round thus starts with [!b,1]. The number of source turns
per round remains P. The time at which V reaches the port changes by
**6566m ticks**. `branch`, `advanceWord`, `wrap` and `ordinary` verify
the source steps, including the live decisions at both boundaries.

## Physical test

The [serial interface](../port_serial/README.md) has an initialization
pass followed by P repeated ten-command tables. W and V determine all
commands, independently of the selector and the round number. The two
inputs differ only at **−2**. One computable western period and blank east
work for both. The patch plus western period is bounded by
46 + T + 2^(2T) cells with T = 6566(P + 1).

The first answer is packet zero. On every packet j the head appears at
**−301** at tick 6566j + 663. The fixed Flash words at **−4904** report it
at tick 6566j + 1118. At tick 6566(j + 1) sites −2, 7, 18 and 27 supply
the stationary input. For j = kP the new selector reaches **7** directly.
The four active labels hold a lane choice and the current head. Label 0
denotes exhaustion.

`events` and `heads` give exact laws at **every tick**. The high channel
accepts either fixed Flash word 2 or 3. With W = 0^m and V = 0^(n−1)1
take the high report for the old waiting 1 at phase 1. The very next high
marks the final bit of V. `gap` rules out any earlier hit between these
two events. The gaps alternate forever between 6566(m + n) and 6566n.
Lean's `spaced a c` uses m = a + 1 and n = c + 1.

For W = 00 and V = 1 the rules are (00, 1, 0011, ε, 01). On input 11,
the waiting 1 at tick 7684 is followed by the last 1 of V at 27382.
The next round's corresponding pair occurs at 40514 and 47080.
Those gaps are 19698 and 6566 ticks. Neither branch ever signals empty.

## Intervention at any round

The tests below are separate continuations of a real orbit. The ordinary
runs require no edits.

* Flip only **−301** at **6566Pk + 663**. This exchanges 11 and 01.
  `reverse` proves that every subsequent regenerated selector differs.
  `unchanged` proves that all future receiving rows still agree below −2.
  `editEvents` gives every detector hit and `editQuiet` rules out any
  empty report.
* In any long round k, flip only **−301** at
  **6566(Pk + P − 1) + 663**. The last singleton changes from 1 to 0,
  so the next source step empties the queue. `cutStops` gives the empty
  reports exactly at **6566(P(k + 1) + j) + 1118** for all j ≥ 0.
  `finalChange` relates that changed packet to the same source simulation.

The payload lengths have no uniform bound over programs. A given program
has two fixed appendant templates. The station retains one selector
between returns. The construction leaves open a reusable store for
arbitrarily many independently chosen writes.

## Verification

Import `Rule30.DoubleRelayAlternateSimulation`. The Lean names above lie
in `Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Serial.Alternate`.
`fifo` and `delay` identify the complete returning word and every symbol
of V. `both`, `correct` and `runs` cover the ordinary simulation and
arbitrarily late selector edits.

```sh
lake build Rule30.DoubleRelayAlternateSimulation
make preload_fast orbit_fast
python3 -m unittest discover -s tests -p test_double_relay_port_alternate.py -v
python3 -m research double_relay_port_alternate 00 1
python3 -m research double_relay_port_alternate 00 1 --bit 0
python3 -m research double_relay_port_alternate 00 1 --edit 6
python3 -m research double_relay_port_alternate 00 1 --edit 5
```

Python counts passes from one, including initialization. The sixth pass
writes the first regenerated selector. The fifth finishes the first long
round. The replay measures the incoming and written packets, all station
returns and every Flash comparison before checking the source trajectory.
