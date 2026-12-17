# Two generated pins, one serial port and a cyclic tag alarm

A Rule 30 orbit writes a pair of digits to two sites. A **single
physical site reads them in FIFO order on consecutive ticks**.
The read mechanism delivers one of four distinct packets to the
next operation. A one-cell change at either pending site reverses
exactly that digit in the serial reading, with no adjustment to the
later commands. The packet determines the next stationary state.

This implements a bounded family of cyclic tag systems on one
stationary return mechanism. The queue and each appendant may be
any of the four words ε, 0, 1, 01. Any nonempty cyclic list of such
appendants works. This language is closed under the actual tag step.

| Queue before the step | Queue after the step | Two physical digits, in read order |
|---|---|---|
| ε | ε | 00 |
| 0 | ε | 00 |
| 1 | Current appendant | 10 |
| 01 | 1 | 01 |

The zero padding is physical. The station distinguishes ε from 0
before they produce the same pair. The empty state is absorbing. An
ordinary 1 step may write a word of length zero, one or two. Selection
of that word takes place during evolution. Preparing the control tape
uses the cyclic list alone.

## The physical route

Use the [five-state station](../overview/README.md) and the fixed
[Watch](../watch/README.md) detector. Each tag step occupies
19698 ticks. The first two 6566-tick passes perform the zero check
and restore the state. The final pass releases a packet and uses the
following three commands, then a seven-command return map.

| Tick within a tag step | Site or interval | Reading |
|---:|---:|---|
| 0 | −6568 through −1 | Fixed alarm word exactly on empty |
| 13665 | −248 through −241 | Released packet |
| 13677 | −255 through −249 | 1, 0, a, 1, 1, b, 1 |
| 13681 | −251 | a |
| 13682 | −251 | b |
| 13704 | −266 through −259 | Packet 2a + b |
| 19698 | Station | Next opening |

The first dense command is 434756. Within it, at tick 12, the two
editable sites are −253 and −250. The rest of that turn followed by
402597 and 140453 consumes the pair. The bounds admit an arbitrary
east continuation beyond the seven-cell strip. No older copy farther
east is needed. At the next tag step the same sites are used again.
For appendant 01, the restored registers swap the digits for all four
possible combinations, even the pair 11 outside the tag language.

## Infinite orbit and interventions

Use the two-phase cycle (01, ε) with initial queue 1. The orbit
repeatedly generates the two-digit word 01, consumes its first
digit, then uses the surviving 1 to generate it again. At every
odd step both slots hold actual queue digits. The detector stays
quiet at every ordinary tick.

At **any** step i, flip the site's 1 in the pending word. Its location
is −253 for even i and −250 for odd i, at tick 19698i + 13677.
The first hit is 6021 ticks later. Thereafter the detector fires
exactly once every 19698 ticks. In particular, changing the second
digit of the first generated 01 at tick 33375 gives a first hit
at 39396. Without an intervention the initial queue 0 gives its
first hit at 19698. In that case changing the first pin at 13677
keeps the detector quiet forever.

The initial rows for 1 and ε differ at site −2 only. All initial
queues share both periodic exteriors and a common patch interval.
For a cycle of m appendants, with T = 19698m, the constructive bound
on patch length plus western period is 46 + T + 2^(2T). Python
materializes a finite cone for replay. Lean covers the entire orbit.

## Lean and replay

Import `Rule30.DoubleTapePentRadixFifoExample`. Names below are
relative to `Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Radix.Fifo`.

* `pending`, `Pending.accept`, `Pending.fifo`, `Pending.causal`,
  `staged_at` and `staged.send` certify the physical writes, serial
  read, interventions and return.
* `Ready.changed_pair`, `Ready.swap_changed` and
  `Ready.changed_report` cover the subsequent orbit including the
  partial pass immediately after the change.
* `Cycle.compiled`, `Cycle.sim`, `Cycle.correct`, `Cycle.trace` and
  `Cycle.report` connect the finite encoding and the raw readings to
  `CTS.next` and `CTS.halted`. At every tick t the alarm fires iff
  t = 19698i and the source is empty after i steps.
* `Example.emitted`, `Example.quiet`, `Example.one`,
  `Example.triggered`, `Example.halt`, `Example.suppressed` and
  `Example.header` prove the two-phase example.

```sh
lake build Rule30.DoubleTapePentRadixFifoExample
python3 -m unittest discover -s tests -p 'test_double_tape_pent_radix_fifo.py' -v
python3 -m research double_tape_pent_radix_fifo 1 --scan
python3 -m research double_tape_pent_radix_fifo 1 --edit 1 1 --scan
python3 -m research double_tape_pent_radix_fifo 0 --edit 0 0 --scan
```

The script's edit arguments are the zero-based step and the pin
index, 0 for the first digit and 1 for the second. With three steps
the first command above for queue 1 has no hits. Editing pin 1 at
step 1 gives hits at 39396 and 59094.

The queue bound is two digits. The two-slot operation reads a
fixed-width padded pair on every pass. The unrestricted cyclic tag
problem still requires more storage and a way to return a growing
word to the same port.
