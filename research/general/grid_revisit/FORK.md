# Querying one record and delivering its bit as machine state

A timing-only lookup can make a pulse arrive sooner or later. If both dates land
in the same phase of all subsequent hardware, the next instruction can see
exactly the same pulse. Here the selected **payload sets the actual state**
entering the next instruction. The value is available to a phase-34 controller
on the same Rule 30 orbit.

For example, this selects record 1 (indices start at 0). Changing its payload
changes the pulse kind while leaving both requests intact.

```sh
python -m research.general.grid_revisit.grid_revisit_phase_fork 011 101
python -m research.general.grid_revisit.grid_revisit_phase_fork 011 111
```

| Requests | Data | First pulse | Tick |
|---|---|---|---:|
| 011 | 101 | high | 21018 |
| 011 | 111 | low | 21006 |
| 000 | 101 | none | never |

The diagnostic checks the phase of the border every tick and samples the
first departure. The last case is silent for all time by induction and finite
propagation. The command-line replay alone checks only a finite time window.

## Layout

At time zero, in increasing site order, a 3,159-cell adapter at ray `j` precedes
an arbitrary sequence of 12,226-cell records. The region west of `j` remains
available for computation. At tick `t`, ray `i` occupies physical site `i+t`.

```text
controller  ←  adapter  ←  record 0  ←  record 1  ←  record 2  ← ...
                             data 0     q0  data 1     q1  data 2
```

Request `k` clears exactly one cell, offset 317 of record `k+1`. This starts an
armed pulse after 238 ticks at the west edge of that record. The 514 cells
supporting this pulse are independent of the payload held there. Each payload
is encoded by choosing one of two fixed patterns. Offset 5605 holds its
complement. Changing the payload generally changes several cells. A record
with no queries or data repeats forever to the east of any finite input.

## How a pulse carries the answer

The idle clock is specified by the effective pair `(x0, x0 OR x1)`. A pulse has
one of three precisely defined local words with a corresponding phase.

| State | Meaning | Word size | Phase |
|---|---|---:|---:|
| base | armed | 38 | 4 |
| low | data 1 | 20 | 18 |
| high | data 0 | 49 | 30 |

The read record is built from two alternatives for the first two tiles,
followed by the adapter tile and seven identical delay tiles. For each input
state, the normalized crossing time is exactly 9,180 ticks. Actual crossing time
adds the output phase and subtracts the input phase.

| Record data | Armed arrives | Low arrives | High arrives |
|---|---|---|---|
| 0 | high | low | high |
| 1 | low | low | high |

The first requested record therefore loads the payload. Every earlier record
relays the loaded state without consulting the address or modifying the data.
The adapter transports low and high in another 2,394 ticks, aligning the
controller input at phase 24. For first request `k` the exact answer tick is

```text
238 + 9194 + 9180*k + 2394 + (0 if data[k] else 12)
```

Both this pulse and the undisturbed earlier border are consequences of ordinary
Rule 30 evolution. The loader takes only the two input sequences and the
western continuation. It never computes the first query or the selected bit.

## Proof and replay

* [Tile tables](../../../Rule30/GridRevisitPhaseForkTable.lean) and
  [certificates](../../../Rule30/GridRevisitPhaseForkCheck.lean) cover all 18
  transitions. Each seven-bit suffix calculation allows arbitrary cells farther
  east of the incoming pulse.
* [Path](../../../Rule30/GridRevisitPhaseForkPath.lean) checks the idle clock
  on every tile, proves that a pulse travels after any compatible wait and
  concatenates those results.
* [Record](../../../Rule30/GridRevisitPhaseForkRecord.lean) proves the literal
  trigger, payload load, unchanged relay and adapter timing.
* [Tape](../../../Rule30/GridRevisitPhaseForkTape.lean) proves the disjoint
  controls, eventual periodicity, arbitrary first query and silence when no
  query is set. For any finite observation time, a single request beyond the
  light cone supplies a proof of the same idle prefix.
* [Fork](../../../Rule30/GridRevisitPhaseFork.lean) exposes `active` and
  `absent`. [The tests](../../../tests/python/general/test_grid_revisit_phase_fork.py)
  regenerate the tables and replay on the bit-parallel runner.

An initial request still selects a record from a supplied tape. The pulse is a
moving internal signal. An intrinsic halt detector needs its own proof that
the observed event occurs exactly on halting runs. Repeated unbounded storage
updates and an effective universal program compiler remain open.

## Conditional loads after the first query

The register can use a generated value to issue another armed pulse. The tap
emits **base** on zero and **high** on one. An arbitrary number of skip records
can relay either state. The final load then has this truth table.

| Live bit | Fresh operand | Load result | NAND result | Extra delay |
|---|---|---|---|---:|
| 0 | 0 | 0 | 1 | 34 |
| 0 | 1 | 1 | 1 | 34 |
| 1 | 0 | 0 | 1 | 0 |
| 1 | 1 | 0 | 0 | 0 |

The [record permutations](../../../Rule30/GridRevisitPhaseForkFetch.lean)
and [tap](../../../Rule30/GridRevisitPhaseForkChain.lean) implement those
truth tables with equal slot dimensions. The [script
theorem](../../../Rule30/GridRevisitPhaseForkScript.lean) accumulates 34 ticks
for every armed instruction. One [short compiler](../../../Rule30/GridRevisitPhaseForkCnf.lean)
uses these instructions to check a supplied assignment. After a fixed offset,
each failed clause and a missing enable bit add one charge. Repeated literals
in that finite compiler have separate initial encodings.

## Reusing one generated bit indefinitely

The XOR variant keeps the register alive and updates it from an independent
operand per pass. The schedule below starts at the first requested payload
`w[k]`. The operand `f[n]` is encoded by one of two plates and visible at the
initial site `-3544 - 5511*n`.

```text
d[0] = w[k]                            t[0] = 12326 + 9180*k
d[n+1] = d[n] XOR f[n]                 t[n+1] = t[n] + 4097 + 34*(1-d[n])
i[n] = t[n] - 675 - 5511*n
```

The live cell at site `i[n]` and tick `t[n]` is exactly `d[n]`. A second
raw cell 383 ticks later, 136 sites west, is one exactly when the arm was
issued. An all-zero operand stream retains the initial bit forever. Its two
possible schedules diverge by 34 ticks every pass even though the western
background is identical. A deliberate change to a single live cell at any
pass flips every later logical value and changes the time and place of the
future reads according to the same recurrence.

```sh
python -m research.general.grid_revisit.grid_revisit_phase_fork_xor 01 10 101 --count 5
python -m research.general.grid_revisit.grid_revisit_phase_fork_xor 01 10 101 --count 5 --flip 1
```

| Pass | Original tick | Original cell | Tick after intervention | Cell before any edit at that tick |
|---:|---:|---:|---:|---:|
| 0 | 21506 | 0 | 21506 | 0 |
| 1 | 25637 | 1 | 25637 | 1 |
| 2 | 29734 | 1 | 29768 | 0 |
| 3 | 33831 | 0 | 33899 | 1 |
| 4 | 37962 | 0 | 37996 | 1 |

The flip takes place after sampling pass 1. It changes the arm at that pass.
The ordinary trajectory requires no interventions. The replay uses the timing
recurrence to choose its sample windows, so these observations are an external
diagnostic. The physical state transition has its own Lean proof.

* [Certificates](../../../Rule30/GridRevisitPhaseForkXorCheck.lean) and
  [plate](../../../Rule30/GridRevisitPhaseForkXor.lean) prove the XOR step.
* [Loop](../../../Rule30/GridRevisitPhaseForkXorLoop.lean) iterates it for
  arbitrary input streams, including all pass counts on one orbit.
* [Input](../../../Rule30/GridRevisitPhaseForkXorInput.lean) proves the
  11,022-site common western background, the finite query layout and perpetual
  idle borders when no request is present.
* [Orbit](../../../Rule30/GridRevisitPhaseForkXorOrbit.lean) proves the raw
  register and armed cells, the intervention law and unbounded retention.

[Guard](../../../Rule30/GridRevisitPhaseForkXorGuard.lean) checks a 6,116-cell
region of a single row. Whenever that check passes, the documented arm and
next register tap follow for any surrounding cells. [Return](../../../Rule30/GridRevisitPhaseForkXorReturn.lean)
proves that after a finite set of requests, any finite prefix of the register
chain recurs on the same moving rays. The bound is 34 times a power of two
whose exponent is the width of the required interval. It need not be the
least period. At any guaranteed return, replacing the live tap with either
value preserves that value on all later guaranteed returns to that ray, with
its original operand. Other guard occurrences in between can carry different
values. This recurrence does not supply a stationary halt detector.

The register and the growing delay coexist on the same signal. The
[conditional counter](COUNTER.md) uses an extra invariant on the register
to branch on zero while passing the delay onward. General recurring
zero tests after decrements remain open.

A [wake receiver](WAKE.md) now keeps a bit behind a common low pulse.
It can recover the bit indefinitely, or combine it with the first two
digits of the elapsed count on a separate receiver.
