# A generated Queue head breaks a stationary clock

On input **1**, the initial one is read at site 86 at tick zero.
It appends a one. The moving Queue reads that generated one at site
176 at tick 98. The [autonomous clock](../free/README.md) receives
its first signal at tick 616. **Site 3 breaks its eleven-tick rhythm
at tick 648.**

Two separate one-cell interventions prevent this break forever.
One changes the writer at tick zero. The other changes only the
generated head at tick 98. Each also removes every marked parse at
the original successful command time. All ordinary examples start
from one finite patch between fixed periodic tails and run without
intervention.

## One program on seven inputs

Start the cyclic tag program `(1, ε, ε)` at phase zero. Each command
consumes one bit and advances the phase modulo three. Only a one
at phase zero appends anything. Mark a one at phase one. Exhaustion
without a mark is a negative outcome.

Watch site 3 on every ordinary Rule 30 tick. It repeats
`10101111100` until an extra high completes **11101**. A simultaneous
spatial alternative is **11011** at sites 0 through 4. Each signal
occurs exactly once on a positive trajectory, and never on a
negative. The break permanently rules out period eleven in any phase.

| Tape | First marked tick | Marked site | Signal at sites 21–27 | Site 3 breaks |
| --- | ---: | ---: | ---: | ---: |
| Empty | — | — | Never | Never |
| 0 | — | — | Never | Never |
| 1 | 98 | 176 | 125 at 616 | 648 |
| 00 | — | — | Never | Never |
| 01 | 6 | 81 | 125 at 363 | 395 |
| 10 | — | — | Never | Never |
| 11 | 770 | 848 | 39 at 869 | 901 |

The negative **10** exercises a generated unmarked head. It writes
a one, misses at the original zero at tick 770, and reads the
generated one at site 890 at tick 818. That command has phase two.
The tape is empty at tick 946 and the clock keeps running forever.

The moving Queue uses period two, a header at site 89 and initial
age `launch(0, tape)`. This external reader certifies the program,
the data addresses and the exact command durations on the physical
orbit. The stationary detector sees only its own local samples.

## Which cells matter

On **01**, changing the original head at site 81 at tick 6 also
prevents all marked parses at that command and keeps site 3 on its
original rhythm forever.

The result on **11** is different. Changing initial site 78 gives
exactly the negative row for 10. But the marked head at tick 770 is
too far east to affect the detector at tick 901. Lean proves that
inverting site 848 then leaves every site through 4 unchanged up to
and including the break. The correspondence of dates on this tape
does not demonstrate a physical signal from that late head.

## Placement

Use the same western half-line as the [free clock](../free/README.md).
It has period 143 to the left of site −4. Place the following 90
bits at sites 1 through 90, lowest site first, then zeros forever.

```python
0x6a4b24a1a5a8e | (bits(tape) << 53)
```

Here `bits` is the 37-bit [Runway](../../compass_queue/flare_runway/README.md)
input code. The first tape bit is at site 86. The second bit is at
site 75 after an initial zero or at site 78 after an initial one.
The fixed lower strip was found by finite search. The initial row
contains no list of candidate dates.

These seven inputs are the established domain of this program and
placement. The proof of the receiver allows any number of trials.
The Queue connection here has a bounded number of commands. A general
connection to arbitrarily late generated marks remains open.

## Verification

Import [QuickStopQueueResult](../../../Rule30/QuickStopQueueResult.lean).
The namespace is `Rule30.Quick.Stop.Free.Port.Queue`.

| Theorem | Guarantee |
| --- | --- |
| `west`, `mount`, `loaded` | The period-143 background supplies dyadic mismatch bounds and the upper strip supplies the raw program |
| `commands`, `correspondence` | Exact raw Queue moves, marked reachability and oscillator loss |
| `simulation`, `single`, `initialized`, `correct` | A functional simulation on all input tapes of length at most two |
| `negative`, `loss`, `exact` | Complete clock histories, the permanent break and the single spatial report |
| `generated`, `single_reject`, `direct_reject` | Writer, generated child and original marked-head diagnostics |
| `early_change`, `long_unchanged`, `late_survives` | Exact causal limitation on 11 |

```sh
make orbit_fast
python3 -m research quick_stop_queue --edits
python3 -m unittest discover -s tests -p test_quick_stop_queue.py
lake build Rule30.QuickStopQueueResult
```

The replay checks the seven ordinary light cones and five separate
edits. The infinite-time guarantees come from the proofs.
