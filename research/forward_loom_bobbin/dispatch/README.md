# A stationary Bobbin alarm after arbitrarily many generated writes

Watch for **0011 at sites −2 through 1**, starting at tick zero.
On the input family below, this word occurs exactly when
[Bobbin](../fifo/README.md) eventually empties.
An equivalent test watches site 2 for the first missing high of
its eleven-tick rhythm. Every negative run keeps that rhythm forever.

The physical decision uses a **stream of arbitrary finite length**.
Each instruction writes one bit, then uses the new bit in the next
gate. In the parity example, toggling any one of these writes during
execution reverses the final alarm. The initial row for each of those
diagnostics is identical. The ordinary computation uses no edits.

The live state passed from instruction to instruction is a single
bit. The stream is finite and prepared in advance. This gives an
intrinsic alarm for a two-state family of Bobbin programs. A general
physical alarm for arbitrary Bobbin tapes and universality remain open.

## Try a four-instruction program

```sh
make orbit_fast
python -m research forward_loom_bobbin_dispatch 001000001001 --source
python -m research forward_loom_bobbin_dispatch 001000001001 --flip 0
python -m research forward_loom_bobbin_dispatch 001000001001 --q 1 --source
python -m unittest discover -s tests -p test_forward_loom_bobbin_dispatch.py
lake build Rule30.ForwardLoomBobbinDispatchClock
```

Each instruction is a triple b,c,d. Start with q = 0. At local tick 32
the station holds b, c and the generated bit w = d XOR q at consecutive
sites. One ordinary Rule 30 tick computes the new q = b XOR (c OR w).

| Instruction | Incoming q | Written w | New q | Tick of new q |
| --- | ---: | ---: | ---: | ---: |
| 001 | 0 | 1 | 1 | 33 |
| 000 | 1 | 1 | 1 | 66 |
| 001 | 1 | 0 | 0 | 99 |
| 001 | 0 | 1 | 1 | 132 |

At tick 163 the receiver takes the final high. At tick 167 it reaches
the alarm pin. Site 2 loses a high at 35,217 and the first 0011 appears
at 35,218. Flipping only the first generated write at tick 32
suppresses the alarm forever. Changing just the initial q site also
suppresses it.

The independent source replay uses the compressed FIFO simulator
from [Exact](../exact/README.md). The corresponding initial
tag tape contains 8,723,620,953,724,441 bits. Selected high commands
occur at phases 1, 3, 3, 1, 3, representing the five states 01101.
Exhaustion occurs at source command 23,143,013,041,924,305.
Rule 30 ticks and source commands have separate time scales.

## Why this tests the specified source

Use the unmodified five-rule table and the X/Y circuit installation
`Fifo.Exact.install verdict [q] gates`. The initial state is one
source input. Replace each instruction by a gate applying its Boolean
map to the last available state. All choices of commands and initial
state give equal raw tape lengths at a given instruction count. The
source tape is very large. The Rule 30 encoder takes the compressed
description of that tape, consisting of the initial bit and the
three-bit instructions.

[Source](../../../Rule30/ForwardLoomBobbinDispatchSource.lean) proves that
each carried state occurs as a real high command on that tape.
A low state gives a phase-one write of 00100 and a high state gives
a phase-three write of 0. The dates strictly increase, with five
complete queue sweeps between the corresponding generation numbers.
[Bridge](../../../Rule30/ForwardLoomBobbinDispatchBridge.lean) identifies each
state with a physical Rule 30 site, and proves the intermediate
write and its immediate use. The final high selects exhaustion.
A final low leaves surviving data forever.

The physical construction realizes these selected state transitions.
It compresses away the many source commands between them.
A separate [external clock](../../../Rule30/ForwardLoomBobbinDispatchClock.lean)
on the same row supports every source command given the input
calibration. It uses the literal 21-bit program moving on 256-tick
strobes and checks legal visits. The fixed detector uses none of
that work.

## Physical path

Let n be the instruction count, T = 33n + 35, and P = 159 + 104T.
The left field has period 143, the right field is blank. At tick zero
a 46-cell [Courier](../../quad/courier/README.md) marker starts at
J = P − T + 7 + 48n. Its last bit carries q. The literal 21-cell
program follows it. The western preparation uses each instruction's
code with a dummy low incoming state. It never evaluates the actual
state sequence. Only the cell J+45 depends on the initial q.

At tick 33k the carried bit is at J+45−15k. At tick 33k+32 the
generated write is at J+31−15k. The next tick uses that exact bit.
At tick T−4 the two cells P+3 and P+4 hold 0 and the final state.
The low cell is precisely the last western cell required by
[Ferry](../../watch_head_canal/ferry/README.md). Its entry accepts either bit,
with arbitrary farther eastern data. Four ticks later the state
arrives at P. The [delivery proof](../../../Rule30/ForwardLoomBobbinDispatchDelivery.lean)
and [board proof](../../../Rule30/ForwardLoomBobbinDispatchBoard.lean)
place the first missing high at 209T+314 on every positive run.

[Edit](../../../Rule30/ForwardLoomBobbinDispatchEdit.lean) checks the effect
of replacing a single generated write at any step. The later stream
and receiver stay prepared for the changed result. For commands
00d this is a running XOR. [Parity](../../../Rule30/ForwardLoomBobbinDispatchParity.lean)
proves that every individual complemented write reverses the final
outcome for every such suffix, of any length.
