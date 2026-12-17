# A one-column halt test for the two-slot cyclic tag orbit

One tag step takes **6566 ticks**. The [FIFO](../radix_fifo/README.md)
generates its two pins and reads them during that single stationary
pass. Watching site **−535 alone** detects an empty queue in either
of two ways. Both tests work at every tick.

* Compare the current value to the value 6566m ticks earlier, where
  m is the number of appendants. A difference occurs at some tick
  exactly when the cyclic tag system halts.
* Use a fixed rule independent of m. At tick t ≥ 4781 the four values
  at t − 4781, t − 4680, t − 101 and t must be 1, 0, 0, 1.
  This occurs at some tick exactly when the cyclic tag system halts.

The source is the actual `CTS.next` on the closed language ε, 0, 1,
01. The cycle can be any nonempty list over this language. The queue
has a two-digit bound. This result leaves open how to store and return
a growing queue.

## How the marker works

The cyclic list alone determines the controls. Only its last entry
has a marked route. All entries start with commands 434756, 402597
and 140453 and finish with seven commands. The state is read back at
the same station after each pass. The two digits at the pins are
padded for singletons.

| State | Queue | Pins | Next state |
|---:|---|---|---|
| 0 | ε | 00 | 0, or 3 on a marked route |
| 1 | 0 | 00 | 0, or 3 on a marked route |
| 2 | 01 | 01 | 4 |
| 3 | ε | 11 | 3, or 0 on a marked route |
| 4 | 1 | 10 | State 0, 1, 4 or 2 for appendant ε, 0, 1 or 01 respectively |

The current pass writes the pins at sites −253 and −250 at tick 545.
Site −251 reads them at ticks 549 and 550. The corresponding packet
controls the return. Once the queue empties, the pass ending a cycle
exchanges the two empty markers. In particular, exactly one of any
two empty states separated by m steps is zero.

The column comparison uses the same two instants within passes j and
j + m. The values agree except possibly at tick 1253 within a pass.
There the column reads 1 precisely for a zero **output** state.
Consequently, once the output of j represents an empty queue, the
comparison always disagrees at 1253. Every disagreement implies that
the queue is empty by the output of j + m. A column without any
disagreement repeats at lag 6566m. This statement does not specify a
least period. A halted column can still repeat at a longer lag.

The four-sample test uses the stock comparison in
`Rule30.DoubleTapePentPulse`. Its completion times are exactly 6566j +
6034 for passes j with output zero. It reports at least once from
each pair of empty outputs a cycle apart.

## A one-site change at any later step

Take cycle (01, ε) and start from 1. The generated pairs alternate
10 and 01 forever. Neither test fires. The initial rows for 1 and ε
differ only at site −2. Alternatively, intervene after evolution has
begun. In pass i, flip the generated 1 at tick 6566i + 545. Its site
is −253 for even i, −250 for odd i. Only that digit changes at the
serial reader. The entire future of site −535 coincides with the
corresponding empty-marker column, including the unfinished pass.

For this change, compare ticks t and t + 13132, and let j = ⌊t/6566⌋.
The two values differ exactly when t mod 6566 = 1253 and either
j ≥ i or both j + 2 = i and i is even. This includes comparisons
starting before the edit. The four-sample test fires at 6566j + 6034
exactly for j ≥ i with ⌊i/2⌋ and ⌊(j+1)/2⌋ of the same parity.

## Proofs and replay

Import `Rule30.DoubleTapePentRadixClockExample`. The following names
are relative to
`Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Radix.Fifo.Clock`.

* `built`, `budget`, `represents`, `offer`, `Staged.read` and
  `Staged.send` give the encoding and the stationary operation.
  For T = 6566m the bound on patch length plus western period is
  46 + T + 2^(2T). Both exteriors are common to the input words.
* `changed_iff`, `after_halt`, `sound`, `heartbeat`, `pulse` and
  `uniform` prove the tests against the source system.
* `edit_site`, `edit_read`, `Staged.same`, `Target.splice`,
  `Target.change_live` and `Target.pulse` give the exact intervention
  laws. `Demo.header`, `Demo.regular`, `Demo.serial`, `Demo.single`,
  `Demo.gap` and `Demo.persistent` cover the alternating example.

```sh
lake build Rule30.DoubleTapePentRadixClockExample
python3 -m unittest discover -s tests -p 'test_double_tape_pent_radix_clock.py' -v
python3 -m research double_tape_pent_radix_clock 1 --steps 12
python3 -m research double_tape_pent_radix_clock 1 --steps 12 --edit 4 0
```

Python builds a finite light cone from repeated pass controls and
records every tick up to 78791 in these examples. The unedited run
has no reports. With the edit at 26809 the first period disagreement
completes at 27517, and the first four-sample report completes at
32298. The edit arguments are the zero-based step and pin index.
