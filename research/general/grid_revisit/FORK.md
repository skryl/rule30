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
