# One Bobbin exhaustion bit feeds another

[Spindle](../spindle/README.md) can evaluate two independent
Bobbin pair records while retaining a third input. A cell at site 7
reports the first result. The same orbit then uses that cell and
the surviving bit to start a second Bobbin NAND. On input 111,
editing only this intermediate cell changes the result from repeated
alarms to permanent silence.

All eight inputs differ only at sites 36, 30 and 31. The initial
controls and eventually periodic exteriors are common. Loading takes
61,500 ticks. Each subsequent block takes T = 86,009 ticks and updates
the slots at sites 4, 6 and 7.

## Quiet evaluation

Start with a, b, c. Use the Bobbin tape bit(a) bit(b) 0 where bit(0)
is X and bit(1) is Y. Two pair updates create the actual daughters
¬a and ¬b. The next three blocks rotate the first two bits as
(u,v) ↦ (v,u XOR v). A merge then changes them to (u OR v,u).
The third slot stays c. The table identifies the literal remaining
queue at each five-command boundary k. B means 00010.

| k | 00 | 01 | 10 | 11 |
| --- | --- | --- | --- | --- |
| 0 | X X 0 | X Y 0 | Y X 0 | Y Y 0 |
| 1 | X 0 X | X 0 Y | Y 0 X | Y 0 Y |
| 2 | 0 X X | 0 X Y | 0 Y X | 0 Y Y |
| 3 | Y Y 0 | Y 00 | B 00 | B 0 X |
| 4 | Y Y 0 | 000 | Y 00 | B 00 |
| 5 and 6 | Y Y 0 | B 00 | 000 | empty |

The seventh block returns e = NAND(a,b), exactly the exhaustion
bit at command 35. In feedback mode the three sites become e,c,e.
This is a 49-visit repeating control and can run forever.
`Loaded.tape` and `Loaded.fed` identify every intermediate
queue and the direct physical handoff into the next evaluation.
All alarm contacts in these quiet stages are disabled independently
of the input.

## Final consumer

After any specified n feedback evaluations repeat the seven blocks
once more, now publishing ¬c,0,e. The following loader transforms
these to e,c,1 and enters the [Spindle NAND](../spindle/README.md)
without a reset. Here a,b,c always denote the three actual bits
entering this last quiet stage. `Run.actual` and `Prepared.consumer`
identify the two operands as the physical readings at site 7,
seven blocks apart. For

    D = 61,500 + (7n + 8) T

both fixed alarms start exactly at D + k T + 952 when Bobbin
on bit(e) bit(c) 0 is empty after 5k commands. Thus for n = 0
the output is NAND(NAND(a,b),c). `Prepared.alarm` covers all
ticks from setup onwards. The stage count is a control parameter.
Every new pair evaluation is a separate source tape encoded by the
preceding output. This construction does not simulate a single
general tag run across those changes of tape.

For n = 0, input 111 first alarms at tick 1,266,578. At tick
663,563 site 7 is the physical zero from the nonhalting first
pair 11. Raising that single cell makes the final consumer loop
on 11. `veto` proves permanent silence including windows spanning
the edit. The natural runs do not use interventions.

## Instructions and replay

| Block | Seven opcodes |
| --- | --- |
| pair | 1 1 4 4 4 0 20 |
| cycle | 1 1 20 2 0 6 4 |
| merge | 4 8 1 13 3 16 11 |
| feedback | 4 1 6 2 6 0 20 |
| publish | 6 23 6 2 3 6 2 |
| load | 0 0 4 4 6 8 8 |
| direct rolling NAND | 20 25 6 6 3 8 11 |

Opcode 13 uses prelude 0, ordinary landing and postlude 2 0.
The separate direct rolling NAND maps (a,b,c) to (b,c,NAND(a,b))
in one block, proved in `Loaded.nand`. The quiet seven-block
evaluations above use their own gates.

```sh
python -m unittest discover -s tests -p test_forward_loom_spindle_circuit.py
python -m research forward_loom_spindle_circuit 101 --loops 5
python -m research forward_loom_spindle_circuit 111 --raw
python -m research forward_loom_spindle_circuit 111 --edit --raw
```

The replay checks each of the returning registers and the spatial
marker at candidate visits. Import `Rule30.ForwardLoomSpindleCircuitEdit`
for all six modules.
