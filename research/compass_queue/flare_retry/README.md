# The same marked command on an input head and a generated head

Use cyclic appendants `(ε, 1)`, starting in phase 0 and marking
a one in phase 0. There are two opportunities for a mark on a
two-bit tape. The second opportunity depends on the intervening
phase-1 write. The stationary detector checks `0011` on sites
−2 through 1 at every tick. A 37-bit installation on the plain
[Flare plate](../flare/README.md) works for all four inputs,
with no inverse preparation.

| Tape | Source launches, shown at physical ticks | Marked launches | First low pair index | First alarm |
|---|---|---|---:|---|
| `00` | 0 with `00`, 6 with `0`, 54 empty | none | none | never |
| `01` | 0 with `01`, 6 with `1`, 790 with `1`, 918 empty | 790 | 402 | 4451 + 26n |
| `10` | 0 with `10`, 2 with `0`, 50 empty | 0 | 15 | 194 + 26n |
| `11` | 0 with `11`, 2 with `1`, 786 with `1`, 914 empty | 0 and 786 | 16 | 205 + 26n |

On `01`, for instance, the first visit to phase 0 discards the zero.
The phase-1 instruction reads the remaining original one at tick 6.
The single one present at tick 790 comes from that write. This
generated one reaches the same marked phase that rejected the
first input symbol.

## Input and receiver

Put s = 9 + 13n for any natural n. For input bits a,b install

~~~
d = 24 if a else 21
z = 0x1e5f68ec78 XOR (a << 32) XOR ((1−b) << d)
~~~

The low bit goes at s, subsequent bits in increasing site order.
Put zeros on the right and the usual period-143 plate with phase
47 at s to the left. The first bit is literally at s+32 and the
second at s+d. These are exactly Queue taps 1 and 4 in every case.
The second address depends on the first input. At fixed a,
changing b changes only its own cell. Changing `11` to `01`
also changes just one cell, s+32.

The moving reader uses a two-tick clock, the instruction lengths
`[0,1]` and the launch age of its input. The sole raw program bit
is read from the evolving upper band. The reader explains the
source correspondence. The physical detector uses only its four
cells and receives no commands or timing information.

After the initial miss, the moving head on `0b` at tick 6 is
the literal b at s+27. On `01` the next marked candidate is tap 7
at s+804 on tick 790, using polarity zero. The first low pair at
the port samples s+3 on ticks 4432 and 4433, after 402 ordinary
waits. The waiting proof tracks the actual entire upper word at
every step. On `00`, the negative trajectory enters the permanent
shield at tick 9.

## What three single-cell changes show

These are separate comparisons. None is required in an ordinary run.

| Original run | Changed site | Tick | New first alarm |
|---|---|---:|---:|
| `11` | First marked head s+32 | 0 | 4451 + 26n |
| `01` | Unmarked writing head s+27 | 6 | 392 + 26n |
| `01` | Generated marked head s+804 | 790 | 4528 + 26n |

The first change produces exactly the initial row for `01`.
The original `11` reader no longer finds any marked parse at that
instant. The resulting ordinary `01` trajectory has its own
calibration. The last change also removes every marked parse at
the intervention, delaying the physical alarm by 77 ticks. The
same detector therefore responds to both visits. The middle edit
instead gives an earlier return. Changing a live head cell in a
row need not implement a legal alternative cyclic tag transition.

This proves an all-tick positive-duration simulation on the four
specified inputs. Encoding the empty tape is silent as well. The
last edit changes timing only. The unedited outcomes do not prove
that the generated letter first decides eventual acceptance at its
launch. There are at most two visits here, and the proof makes no
claim about arbitrary tapes or an unbounded sequence of visits.

## Reproduce

```sh
lake build Rule30.CompassQueueFlareRetryRun
python -m research compass_queue_flare_retry --station 7
python -m unittest discover -s tests -p test_compass_queue_flare_retry.py
```

The namespace is `Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Retry`.
See `literal`, `retry`, `toggleSecond`, `firstTrial`, `write`,
`secondTrial`, `report`, `sender`, `actual`, `response` and
`correct`. The generic `Rounds.afterFlip` theorem checks a
one-cell diagnostic partway through any 11-tick wait. It carries
the whole upper trajectory through the rest of that wait.
