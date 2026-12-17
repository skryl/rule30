# The first pulse writes a bit that the second pulse uses

An unprimed Rule 30 receiver handles any finite binary input string.
Each high contributes one pulse of exactly the same kind at its own
position. A low contributes nothing. The first pulse installs a
persistent marker at a stationary port. The next pulse meets that
marker and reports exhaustion. There is no designated final pulse.

For the corresponding [Bobbin](../../forward_loom_bobbin/fifo/README.md) X/Y tapes,
the fixed four-cell detector `0011` at −2…1 fires if and only if the
ordinary cyclic tag run empties. If the second high has zero-based
index n, the first report occurs at tick **477 + 143n**. With zero or
one high the detector is dark forever. All ticks are included starting
at initialization.

## The physical register

At tick `457 + 143n`, site 9 holds the bit left by earlier inputs.
Site 5 holds the current input. Eleven ticks later site 6 shows their
AND. If low, site 9 holds their OR and retains it at the next clock.
The carry triggers the first report nine ticks later.

| Stored bit | Input | Site 6 after 11 ticks | Site 9 at next clock |
|---:|---:|---:|---:|
| 0 | 0 | 0 | 0 |
| 0 | 1 | 0 | 1 |
| 1 | 0 | 0 | 1 |
| 1 | 1 | 1 | report |

Appending any number of zeros gives **exactly the same initial row**.
The stored state is readable forever after the last pulse on a quiet
branch. No clock samples are needed to recognize halting.

Use the [Cascade construction](../../compass_growth/counter_race_division/README.md)
without either preliminary comparison field. Each high supplies
index `13n + 3`. The bare incoming pulse is silent and installs a marker.
The lower region is restored with all subsequent requests in place,
even for a request list that continues past the second pulse.
On a marked port that same incoming pulse launches the alarm. At
length L the initial row agrees with one common period-143 ether
outside `[6−32(457+143L), −40]`.

## Which Bobbin computation this represents

The live register starts with five 2s in the FIFO of one positions.
Each input supplies five residue-3 guards, with one of them to the
left of the register if high and all to the right otherwise. Every
future guard is delayed by two applications per round of
`3 → 333033`, `0 → 0`. Load the resulting word through X/Y and
one trailing zero. After two ordinary installation sweeps, each input
acts through two further sweeps.

* On a low the five 2s become five 1s and then five 2s again. An
  already armed register of five 1s similarly returns to itself.
* On the first high, the 2s produce 2s again at phase 1. Reading those
  at phase 0 produces five 1s.
* On a later high, the 1s instead produce five 3s. Their next read
  deletes them. The remaining guards can only drain.

The first high of each group is located on the actual binary tape
with its command phase, appendant and physical source successor. The
clock relation covers every group through the erasing read. It
predicts eventual exhaustion before residual guards finish draining.

The physical representation is compressed. The source tape expands
exponentially, while the physical patch is linear in input length.
The initial finite input supplies all possible pulses. Only the
retained bit and the current request control the next decision. A
general live Bobbin queue producing fresh requests remains open.

## Verification

[Source](../../../Rule30/MovingReelSpark.lean) and
[commands](../../../Rule30/MovingReelSparkSource.lean) establish raw writes and
rereads. [Port](../../../Rule30/MovingReelSparkPort.lean) proves the two
distinct responses and preservation of every later request.
[Bell](../../../Rule30/MovingReelSparkBell.lean) proves the exhaustion equivalence,
exterior and first hit. [Pins](../../../Rule30/MovingReelSparkPins.lean) and
[Register](../../../Rule30/MovingReelSparkRegister.lean) give the physical logic
and the indefinite retention theorem.

```sh
lake build Rule30.MovingReelSparkRegister
python3 -m unittest tests.python.moving_reel.test_moving_reel_spark
python3 -m research moving_reel_spark 101 --source --full
python3 -m research moving_reel_spark 100 --source --full
```

Literal `101` consumes 294,165 source commands. Its Rule 30 report
occurs at tick 763. Input `100` has the same 122,121 source cells
and survives forever. Native AVX-512 replay with the first high at
index 19 and the second at 63 returned the first report at 9,486.

The replay also tests single-site interventions separately. Setting
site 9 at the first high advanced the report to 3,194 in that long
example. Clearing it at the second suppressed the report through
9,486. These are finite diagnostics. Neither intervention is part of
the autonomous theorem.
