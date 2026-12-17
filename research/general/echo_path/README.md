# A NAND cell chooses both inputs of the next gate

At every address the left cell of a late write chooses one of two
specified **pairs**. Both bits of the selected pair become real inputs
to the next gate. A single diagnostic flip can change every subsequent
NAND on an infinite orbit. The physical program remains intact even
when the two choices differ in both bits.

There are two encodings. A finite list of such instructions uses
the [archive](../wave_archive/README.md) background and can contain any sequence
of choices. An infinite experiment repeats a fixed instruction list
on a different, eventually periodic background. Its first eight gates
visit all four pair codes. The bit passed between gates is still a
single NAND result. No growing queue of independent bits is implied.

## Replay

```sh
python3 -m research echo_path 00 0011 0111 1011 1100
python3 -m research echo_path 00 --loop 1
python3 -m research echo_path 00 --loop 1 --flip 1
python3 -m unittest discover -s tests -p test_echo_path.py -v
```

An instruction gives the pair for a 0 result followed by the pair for
a 1 result. For example `0111` gives 01 on 0 and 11 on 1. Each
`--flip` names a zero-based gate. The example changes just one cell
at tick 80, site −40.

| Gate | Inputs | Early pair | Late pair | Next inputs | Next inputs after the flip |
| ---: | --- | --- | --- | --- | --- |
| 0 | 00 | 10 | 10 | 11 | 11 |
| 1 | 11 | 01 | 01 | 01 | 11 |
| 2 | 01 | 10 | 11 | 11 | 10 |
| 3 | 11 | 01 | 01 | 11 | 00 |

The inputs, early pair and late pair columns describe the ordinary
experiment. For gate 1 the flip changes its late pair to 11. At gate 2
the two experiments differ in the early pair. At gate 3 they agree
on the early pair but differ in the late pair.

## One physical transition

Measure sites relative to the first site of a gate. The code for
inputs `cb` is the fourteen-cell code in
[the second write](../echo_archive/README.md). Write `q = NAND(c,b)` and
`uv` for the pair chosen by this instruction on q.

| Tick | Physical sites | Reading |
| ---: | --- | --- |
| 0 | 0, 4 | NOT c, c |
| 5 | 5, 9 | q, b |
| 17 | −9, −5 | 1, q |
| 62 | −58, −54 | 1, 1 |
| 75 | −45, −41 | NOT u, u |
| 80 | −40, −36 | NAND(u,v), v |

The last three readings are on the same two rays. At tick 75 all
fourteen cells encode `uv`. The next gate starts 45 physical sites
farther left. Absolute ticks and sites for gate k use offsets 75k
and −45k.

Each transition consumes five instructions. Their widths are
26, 24, 22, 24 and 24 rays and their durations are 17, 15, 13, 15
and 15 ticks. The first extracts the actual left cell written at tick 5.
The next two encode the pair choices. The last two use the same
terminal command as the archive. A verified finite strip bounds each
instruction's dependence on the unknown cells to its right. Inverting
the instructions from last to first constructs a single initial row,
without needing the runtime choice q.

The ordinary sender has the first and fifth cells of a six-cell packet
at tick 17. Replacing the tick-5 left site by either value forces that
value into this packet, even if the right site is edited independently.
The gate then produces the corresponding complete fourteen-cell code.
The theorem `branch` checks the full remaining left half-line in both
cases. This allows the computation to continue after any choice.

## Two regimes

For a finite list of n tables, the exceptional interval is bounded by
`-1964-2661*ceil(n/2)` through 13. The period-2661 left field and
the blank right tail are common to all inputs. At the end of the list
the answer enters the indefinite two-bit recurrence of the archive.

For an infinite repetition of a nonempty word, extending the program
by one more table leaves the first 120 rays of the previous table's
input already fixed. More precisely, if two desired continuations
agree on m cells, their inversions through the same table agree on
120+m cells. This defines a single infinite left field. It returns
after the duration of one word, translated by 120 rays per gate.
The finite-window return theorem gives eventual spatial periodicity.
The period can be very large and is not explicitly enumerated. The
short replay is exact because later tables cannot affect its window.

The fixed loop repeats `0011 0111 1011 1100`. A group of eight gates
returns to 00 or 11 when started there. A change to any NAND cell
selects a different next pair, and every later NAND differs. For
this result each instruction's two options must have different NAND
values. The loop has this property. Some output differences appear
at the early write, some only at the late write.

There are also common observation times when arbitrarily many disjoint
eight-gate groups are active together. If group i starts after s groups,
the next chosen start is `s + 2^(14+960*(s+1))`. The dyadic return
of the appropriate right strip aligns every earlier group. The wide
spacing is only used for simultaneous observation.

## Proof index

Modules live in `Rule30.Crossing`, under the namespace
`Rule30.PhaseReader.Memory.Route.Waves.Dock.Echo.Path`.

| Module | Main results |
| --- | --- |
| `EchoOutput` | `State.sender`, `protected_send` extract the actual late result |
| `EchoMap` | `Present.route` verifies all 16 possible pair choices |
| `EchoBranch` | `branch`, `forced`, `moves` prove causal selection and continuation |
| `EchoSweep` | `fixed_tails`, `reached`, `end_state` prove arbitrary finite lists |
| `EchoField` | `fixed_point`, `periodic` construct the infinite left field |
| `EchoLoop` | `each`, `all_later` prove indefinite operation and subsequent effects |
| `EchoPhysical` | `measured`, `measured_forever` identify all physical samples |
| `EchoOrbit` | `Orbit.covers`, `Orbit.effect`, `Orbit.growing` give the concrete loop |
