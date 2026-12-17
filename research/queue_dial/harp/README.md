# Two positive affine copies feed a recurring physical AND gate

[Harp.affine](../../../Rule30/QueueDialHarpResult.lean) connects a late sender to
an early receiver on the [Tern](../../penta/tern/README.md) clock. On the same
autonomous Rule 30 orbit, that receiver uses the bit in a physical
AND test, then the circuit emits it again. Two consecutive senders
carry independent data. Toggling either or both once changes the
corresponding later inputs and the receiver recomputes the gate.

**Capacity is two bits.** Every stage exchanges the same two values.
Every child on one parity shares a lane. The construction realizes
the delayed equalities by recurrence, with earlier copies along the
way. There is no isolation of individual child records or arbitrary
token stream. This is a 33-block test circuit. It does not run Tern's
universal program or provide a stationary detector.

## All visits on one row

A block k starts at tick 39k and has origin −18k. A visit takes
33 blocks. Let S be the number of initial tokens. Every
`Tern.start` gives a positive even S, and every positive even S
works. For visit j and each child i = 0,1,2 use

```text
k = 33j + 11i + 2                 sender block
m = 33(S + 3j + i)                receiver block
m = 3k + (33S − 6)                common affine law
```

| Event | Tick | Site |
|---|---:|---:|
| Emit NOT u | 39k + 7 | −18k |
| Emit u | 39k + 8 | −18k − 1 |
| Admit u | 39m | −18m − 1 |
| Admit NOT (u XOR v) | 39m | −18m + 2 |
| Output NOT (u AND NOT v) | 39m + 7 | −18m |
| Output u AND NOT v | 39m + 8 | −18m − 1 |

Here v is the next sender's bit, physically emitted at block k + 11.
The [general law](../../../Rule30/QueueDialHarpLaw.lean) holds simultaneously
for k = 11r + 2 and m = 3k + 22N − 6 for every r ≥ 0 and N ≥ 1 on the
same initial row. Put N = 3S/2 for the three-child grouping above.
The delay from emission to admission is 858(N + r) − 86 ticks.

## The repeated stage

Each stage takes eleven blocks. Before its first admission the two-bit
packet contains [Quint](../quint/README.md) encoding of u and u XOR v.
The [Seesaw comparison](../seesaw/README.md) admits u and physically
computes u AND (u XOR v), equal to u AND NOT v. The next block
prepares the [sender](../../../Rule30/QueueDialHarpPulse.lean). The sender uses
three 13-tick commands with values 153066, 140453 and 140453.

| u,v | Phase before emission | Phase after emission | Phase after one late flip |
|---|---:|---:|---:|
| 00 | 2 | 2 | 0 |
| 01 | 0 | 3 | 1 |
| 10 | 4 | 0 | 2 |
| 11 | 1 | 1 | 3 |

[Continuation](../../../Rule30/QueueDialHarpLoop.lean) preserves both bits
and returns the exchanged pair v,u for the next stage. After a late
flip it instead puts v,NOT u in that same register. The
[physical clock](../../../Rule30/QueueDialHarpClock.lean) and
[western field](../../../Rule30/QueueDialHarpMedium.lean) give one fixed
periodic western exterior and a blank eastern exterior for all four
input pairs.

## Causal diagnostics

[One intervention](../../../Rule30/QueueDialHarpEdit.lean) is a literal cell
flip at the emitter at tick 39k + 8. Every later early input on
that lane changes. The other lane's early inputs remain unchanged.
The auxiliary input and gate depend on both lanes.
[Two interventions](../../../Rule30/QueueDialHarpPair.lean) 429 ticks apart
can alter the two bits independently. If the first two emitted bits
are u,v and the edits are d,e, the later receiver triple is

```text
u XOR d,   v XOR e,   u XOR d
```

For S = 10 and j = 1, the sender blocks are 35,46,57 and the
receiver blocks are 429,462,495. With initial data 10, the emitted
triple is 010. Changing the first output alone gives later inputs
111 and gate values 000. Changing both first outputs gives inputs
101 and gate values 101.

## Checks

```sh
lake build Rule30.QueueDialHarpResult
make orbit_fast preload_fast
python3 -m research queue_dial_harp 10 1
python3 -m unittest discover -s tests -p test_queue_dial_harp.py
```

The [replay](queue_dial_harp.py) starts 13 ticks before the first
admission. It samples both early inputs and both polarities of the gate
and sender at every stage through the final use.
