# Remote writes can select the next word test

A single Rule 30 orbit now performs any finite sequence of two
instructions. Both return the same physical interface with the full
remaining program in place. The first instruction can reach a literal
bit at any positive multiple of four rays from its input. The second
can examine a word of any finite length. Either can follow either.

| Instruction | New command | Scheduled duration |
| --- | --- | ---: |
| `D=b` | Write `b XOR q` on the storage ray and pass the written bit on | D/2 + 744 |
| `zW` | NOR of q and every bit of W | 2,088 + 1,886 × length(W) |

Here q is the incoming command. A one complements the addressed
datum and a zero leaves it unchanged at the contact tick. The new
command can in turn select how the next bit is written. The final
command enters the indefinitely repeating [output track](../courier/README.md).
The initial row has a finite patch between a fixed left background
of period 12,926 and a blank right background.

## One orbit

```sh
make orbit_fast
python3 -m research quad_rhythm '400=1 z000 1200=1' --q 0
python3 -m research quad_rhythm '400=1 z000 1200=1' --q 1
python3 -m research quad_rhythm '400=1 z000 1200=1' --q 0 --replace 0
python3 -m research quad_rhythm --check
```

The first two runs differ at one initial site. The first remote
operand is also an independent single site, 400 rays below it.

| Tick | Observation | q initially 0 | q initially 1 |
| ---: | --- | ---: | ---: |
| 200 | Written bit on first storage ray | 1 | 0 |
| 944 | Command at word test | 1 | 0 |
| 945 | Written launch bit | 0 | 1 |
| 8,690 | Command at second remote read | 0 | 1 |
| 9,290 | Written bit on second storage ray | 1 | 0 |
| 10,035 | First output marker | 1 | 0 |

In the first run the word-test pulse actually arrives at 8,736.
The second remote operation starts 46 ticks earlier on the idle
interface. The two calculations can overlap because the next
operation is proved for every possible higher continuation of the
interface.

The third command is a separate diagnostic. It flips only the bit
written at tick 200. The subsequent test switches from slow to fast
and the final answer changes. No such intervention is needed in
either of the first two runs.

## How the read feeds the next operation

Ray j denotes physical site j+t at tick t. In these coordinates an
update is `x[j] XOR (x[j+1] OR x[j+2])`. A live command has the
first two bits q,1. On a blank interval this pair moves down two
rays per tick. After D/2 ticks it meets b and leaves `b XOR q,1`.
The original b stays on its own ray throughout the wait.

Two guard rays immediately below b begin at 0,1. Before contact
their values at time t are

```text
t mod 2,  NOT (b AND (t mod 2)).
```

The lowest guard and the OR of the two guards are identical for
both inputs. This is all that can affect lower rays. In particular
a remote datum can be changed without any new preparation below the
guards. At contact the two guards are back at 0,1. Seven more ticks
produce the three bits `b XOR q,1,1` at a lower boundary. A 989-ray
adapter then takes 737 ticks to turn either triple into a standard
command. It tolerates arbitrary data above the triple.

The word test uses the [variable-delay records](../delay/README.md).
The launch writes `NOT q` at one tick. This selects a channel delay
of 1,159 or 1,205 ticks. Each stored one adds 46 ticks. A final
928-tick block converts the marker back to a command. The total
extra delay is 46 times the sum of q and the word's weight. At the
scheduled tick the command is one exactly when this delay is zero.

The [encoder](quad_rhythm.py) prepares each stage by inverting a
known boundary signal from the desired future row. It never needs
to evaluate q. The proofs allow an arbitrary continuation below
the chain. The public replay chooses the periodic output track and
synchronizes the inverse scan with its left background.

## Verification and limits

Import `Rule30.Quad.GliderRhythmRun`. Names below are relative to
`Rule30.Quad.Glider.Rhythm`.

| Modules | Main results |
| --- | --- |
| [FrontierPath](../../../Rule30/Quad/GliderFrontierPath.lean) | `Glider.Frontier.verified` checks finite propagation bounds for unrestricted continuations. It combines direct light cones with bit sets of possible boundary words. |
| [Gate](../../../Rule30/Quad/GliderRhythmGate.lean), [Cross](../../../Rule30/Quad/GliderRhythmCross.lean) | `Port.write`, `Working.full`, `Working.gate`, `nor` |
| [Front](../../../Rule30/Quad/GliderRhythmFront.lean), [Memory](../../../Rule30/Quad/GliderRhythmMemory.lean) | `Gap.finish`, `Guard.merge`, `contact`, `remote` |
| [Chain](../../../Rule30/Quad/GliderRhythmChain.lean), [Seed](../../../Rule30/Quad/GliderRhythmSeed.lean) | `Machine.step`, `Machine.append`, `Machine.finish`, `Machine.readTest`, `Machine.testRead`, `independent` |
| [Run](../../../Rule30/Quad/GliderRhythmRun.lean) | `release`, `tails`, `forever` |
| [Replay tests](../../../tests/python/quad/test_quad_rhythm.py) | Independent physical runs and single-cell diagnostics for `Machine.replace` and `Machine.redirect` |

All gap lengths, word lengths and finite program lengths are covered
by induction. The numerical replays exercise examples. Each remote
read uses a fresh prepared operand. Later operands are literal bits
when their instructions begin. Preparing later operands may change
many sites of the initial row. Repetition on the output track
carries the same final command. This proves data-dependent control
through arbitrarily many finite stages. A finite program that keeps
choosing and revisiting writable memory without a predetermined
number of stages remains open.
