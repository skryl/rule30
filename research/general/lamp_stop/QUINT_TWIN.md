# Two independent inputs and a 70-tick instruction

A [Quint register](QUINT.md) takes two single-cell inputs, makes a new
instruction from them and executes it. The same pair of input sites
works for **every two-input Boolean table**. Swap either input at
entry and every other cell of the prepared row can stay fixed, even
when the gate feeds further commands and a stationary alarm.

## Follow one operation

The register's eastern endpoint is `j` at the start of a job. A job
specifies a truth table and an operand `o`. The running register brings
a bit `b` from the preceding job.

| Tick | Absolute sites | Physical meaning |
|---:|---|---|
| 0 | j−4 and j−14 | Live bit b and operand o |
| 20 | j−13 | Generated instruction d = b XOR o |
| 40 | j−29 through j−16 | A 14-cell register encoding both inputs |
| 70 | j−32 | The live bit for the next job, given by the selected truth table |

The two inputs enter four 10-tick sections. The intermediate
instruction is a real input to the last two of those sections.
Forcing the command to either value `e` changes the stored operand to
`b XOR e` while retaining `b`.

| Live bit b | Operand o | Natural command | State at tick 40 | State if command inverted |
|---:|---:|---:|---:|---:|
| 0 | 0 | 0 | 0 | 2 |
| 0 | 1 | 1 | 2 | 0 |
| 1 | 0 | 1 | 1 | 3 |
| 1 | 1 | 0 | 3 | 1 |

Three further 10-tick sections map the four states into two canonical
register words. The selection of those sections depends only on the
truth table. A 1 is encoded as state 1 and a 0 as state 3. The next
job starts at tick 70 with endpoint `j−28`.

The [earlier generated-command construction](QUINT_WIRE.md) runs a
binary command and a general five-state program. This shorter path
uses specialized sections for the Boolean tables. The full prepared
western continuation for each table now works unchanged under all
four choices of the two input pins.

## Try it

```sh
python3 -m research.general.lamp_stop.quint_twin XOR:1 XOR:0 AND:1 --alarm --scan
python3 -m research.general.lamp_stop.quint_twin XOR:1 XOR:0 AND:1 --alarm --scan --flip 0 operand
python3 -m research.general.lamp_stop.quint_twin XOR:1 XOR:0 AND:1 --alarm --scan --flip 0 command
python3 -m unittest tests.python.general.test_lamp_stop_quint_twin
```

The register starts at zero. XOR with 1 makes it high. XOR with 0
and AND with 1 preserve that result. Both interventions suppress
the ordinary alarm and change all three intermediate register words.

| Raw trace | Ordinary | Flip the first operand | Flip the first command |
|---|---|---|---|
| Entering bits plus final answer | 0111 | 0000 | 0000 |
| Operand pins | 101 | 101 | 101 |
| Generated commands | 110 | 001 | 101 |
| Stored states at ages 40, 110 and 180 | 213 | 002 | 002 |
| Stationary alarm tick | 27915 | None | None |

The simulator records a pin before applying a diagnostic flip at
that tick. The normal run requires no edits. The simulator scans
through tick 27916. Lean proves the exact event law for **all** ticks.
For a hexadecimal job such as `0x6:1`, mask bits from least to most
significant specify outputs for inputs 00, 01, 10 and 11 respectively.

## A live stream

An infinite instruction sequence has a single initial installation.
Each individual site depends on finitely many instructions. For an
XOR stream, each emitted command becomes the next live bit. Inverting
an operand at entry flips the current command and every later one.
Inverting a generated command changes every later command.

Eventually periodic jobs admit an eventually periodic western
exterior, common to both initial live bits, and a blank east. The
spatial period can depend on the jobs and the existence bound is large.

The [mixed counter program](QUINT_RAIL.md) also lets a computed bit
start arithmetic, then feeds the physical zero test back into another
Boolean instruction.

## Scope

A new live bit physically drives each subsequent operation.
Operand and command interventions are single-site changes at the
entry or intermediate time of the chosen job. Changing a later
operand in the initial encoding can require changes at many sites.
The western preparation supplies the instruction sequence and the
extra operands. The alarm installation uses the number of jobs in
advance. A reusable unbounded memory and a stationary alarm for an
unknown stopping time remain open.

## Verification

- [Input sections](../../../Rule30/LampStopQuintTwinCards.lean), [two independent pins](../../../Rule30/LampStopQuintTwinPort.lean) and [use of the generated command](../../../Rule30/LampStopQuintTwinRun.lean)
- [Sixteen certified tables](../../../Rule30/LampStopQuintTwinTables.lean) and [single operation](../../../Rule30/LampStopQuintTwinGate.lean)
- [Programs and interventions](../../../Rule30/LampStopQuintTwinScript.lean) and [stationary detector](../../../Rule30/LampStopQuintTwinAlarm.lean)
- [Infinite instructions](../../../Rule30/LampStopQuintTwinStream.lean), [periodic stock](../../../Rule30/LampStopQuintTwinPeriod.lean) and [permanent intervention effects](../../../Rule30/LampStopQuintTwinLoop.lean)
- [Simulator](quint_twin.py) and [tests](../../../tests/python/general/test_lamp_stop_quint_twin.py)
