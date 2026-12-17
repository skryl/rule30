# A choice of two arbitrary programs using one bit

[Trigger.chooseJob](../../../Rule30/PentaTriggerControl.lean) uses one fixed
[five-phase table](../overview/README.md). Supply two arbitrary two-counter jobs
with their initial configurations and a nonnegative depth k.
In the Rule 30 installation, **only site 2 differs** between the two
possible selections. A low selects the first job. A high selects the
second. An externally scheduled observation reports exactly when the
selected job halts.

The selector is a real piece of queue data. It is consumed and
generated again on each of the next k+1 sweeps. The same Rule 30
orbit supplies each generated bit at its own moving visit. The
[causal test](../../../Rule30/PentaTriggerCausal.lean) changes one of these
bits in the *cyclic tag machine* and leaves its entire remaining
queue and phase unchanged. That switches which job executes.
There is no intervention in the Rule 30 proof.

This is a programmable branch with a finite, selectable number of
opportunities to change it. Neither the number of instructions taken
by the chosen job nor its answer is supplied to the compiler. The
[physical reader](../visits/README.md) still computes where and when to
observe. A stationary detector responding directly to an arbitrary
job's halt is open.

## The four-sweep branch

Write u and v for the two compiled words of high positions modulo five.
At the end of the delay, the high-position queue is

    [1 if selected]   0001301   choose(u,v)   3330010030011013113

Omit the square-bracketed digit entirely for a low. The [gate
proof](../../../Rule30/PentaTriggerGate.lean) checks the following write phases
on four successive sweeps. The left and right adapters leave no
descendants.

| Selection | Start | In the selector | End | Remaining high positions |
|---|---|---|---|---|
| Low | 0310 | 0000 | 3100 | u |
| High | 0033 | 2030 | 0330 | v |

The first three digits at the end match the last three at the start.
The next sweep thus sees the required phase without any external
reset. The last phase is zero in both cases. The selector emits the
complete selected word, including digits 4 that can call the program
on the next sweep.

## Repeated writes and reads

The [delay](../../../Rule30/PentaTriggerDelay.lean) surrounds the selector
with nested words made only of digits 0 and 3. Each 3 generates a
single low, advancing the write position by one. Each 0 generates
a high followed by four lows, advancing the position by zero modulo
five. A high at the initial gate generates an extra 10000 at every
copy. A low lets the ordinary first low of the next word take its place.

The first k generated choices occur at phase zero, the last at
phase one. [Trigger.cost](../../../Rule30/PentaTriggerDates.lean) proves that
the j-th generated choice, numbered from one, is exactly 5(j−1)
binary commands later on the high run. The tape lengths at installation
are equal. The first read of the generated bit is simultaneous in
*command number*. Its Rule 30 tick may differ.

## Exact replay

The sample table has two labels. Label zero halts and label one
increments X and goes back to itself. Here k = 2. Both inputs have
633,713,826,550,335 binary symbols, represented by a shared graph.

| Generated read | Low command | High command |
|---|---:|---:|
| 1 | 633,713,826,550,335 | 633,713,826,550,335 |
| 2 | 995,524,955,218,745 | 995,524,955,218,750 |
| 3 | 1,153,409,060,475,711 | 1,153,409,060,475,721 |

The replay checks the entire selected queue and then advances one
instruction. Altering read 2 in the tag simulation reverses the result.
The tests also run small pairs directly with ordinary binary pops
and appends, including edits at each of five generated choices.

```sh
lake build Rule30.PentaTriggerDates
python -m research penta_trigger --depth 2
python -m research penta_trigger --depth 2 --edit 2
python -m unittest discover -s tests -p test_penta_trigger.py
```
