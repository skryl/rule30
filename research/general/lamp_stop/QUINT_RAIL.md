# A Boolean instruction can start a counter and use its zero test

The [70-tick Twin gate](QUINT_TWIN.md) and the
[clock-rail counter](../../../Rule30/GridRevisitClockRailCounterRestartScript.lean)
can now hand control to one another on the **same Rule 30 orbit**.
A fresh counter accepts a live marker from the register. Its zero test
returns to the register as the next bit. Gate and counter blocks can
alternate any finite number of times.

```text
live b ──► generated ¬b ──► marker b, count 0
                                │
                        arithmetic records
                                │
next gate ◄── live [count = 0] ◄┘
```

The input tape contains the operations and their fixed timing
information. The loader does not evaluate test results, intermediate
marker values or partial sums.

## What a counter block does

At tick 0 the input is at site `j−4`, where `j` is the east end of
the 14-site register. The first six ticks have a common effect on
the western preparation. Tick 6 puts the complemented input at
`j−7`. In four more ticks a fixed 19-site adapter uses this single
cell to launch a zero count with the original marker. If the counter
program takes `T` ticks and spans `W` rays, a second 19-site adapter
finishes after seven further ticks. At tick `17+T` the resulting
Quint register ends at `j−21+T−W`.

Let `c` be the count and `m` the marker. Read commands left to right.
All updates in a row use the old values.

| Command | New count | New marker | Ticks | Rays |
|---|---:|---:|---:|---:|
| `+` | c+1 | 1 | 1275 | 1816 |
| `-` | c−1, requires c>0 | 0 | 1275 | 1816 |
| `.` | c | 0 | 1275 | 1816 |
| `1` | c+m | m | 495 | 713 |
| `0` | c+(1−m) | m | 495 | 713 |
| `?` | [c>0] | [c>0] | 495 | 724 |
| `!` | [c=0] | [c>0] | 495 | 724 |

A job like `R:1++--` starts a counter, conditionally adds one
according to its marker and then performs two increments and two
decrements. The final bit is 1 if that count is zero.

## A chain of balance tests

Start with the live bit high. For each input segment, first use
`XOR:1` to invert the running bit. Then run a counter block beginning
with `1` followed by the segment. If every earlier segment balanced,
the new counter begins the segment at zero. If a previous one left
a positive count, the extra charge keeps this and every subsequent
test low. Lean proves this for an arbitrary list of segments,
provided each segment by itself has no decrement at zero when started
from zero. There is no bound on the largest count.

```sh
python3 -m research.general.lamp_stop.quint_rail XOR:1 R:1++-- XOR:1 R:1+- --bit 1
python3 -m research.general.lamp_stop.quint_rail XOR:1 R:1++-- XOR:1 R:1+- --bit 1 --flip 0
python3 -m research.general.lamp_stop.quint_rail XOR:1 R:1++-- XOR:1 R:1+- --bit 1 --flip 1
```

| Observed cells | Ordinary | Flip first XOR | Flip first marker |
|---|---|---|---|
| Entering bits and final answer | 10101 | 11010 | 10010 |
| Command pins at each operation | 0101 | 0010 | 0110 |

The simulator records a pin before a diagnostic edit. A rail
command pin is the complemented marker at local tick 6. A gate
command pin is its generated XOR at local tick 20. Either edit
changes the next counter's behavior. For a chain of balanced inputs,
inverting any generated gate or marker pin suppresses the final alarm.

## Stationary detector

The 193 fixed sites from −194 through −2 report only at the designated
tick and only for a high final result. This holds for all ticks,
including before the counter starts, for any valid mixed script.
Replacing one command pin gives the corresponding event law whenever
the resulting arithmetic is legal. The alarm installation has a blank
east and an alternating western exterior.

A small sample uses two empty arithmetic segments after the conditional
charges. The unedited alarm appears at tick 100201. Inverting the
first rail pin suppresses it. The simulator scans through tick 100202.

```sh
python3 -m research.general.lamp_stop.quint_rail XOR:1 R:1 XOR:1 R:1 --bit 1 --alarm --scan
python3 -m research.general.lamp_stop.quint_rail XOR:1 R:1 XOR:1 R:1 --bit 1 --alarm --scan --flip 1
python3 -m unittest tests.python.general.test_lamp_stop_quint_rail
```

## Limit of this result

Each block can use an unbounded natural number. Between blocks only
the zero-test bit is promised to survive. The next block starts a
fresh count. The order of operations and the alarm's nominal delivery
time are chosen at installation. Preserving multiple unbounded values
through such decisions and handling an unknown stopping time are open.

## Verification

- [Two physical adapters](../../../Rule30/LampStopQuintRailPort.lean) and [ordinary run and marker edit](../../../Rule30/LampStopQuintRailRun.lean)
- [Mixed instructions](../../../Rule30/LampStopQuintRailProgram.lean) and [all-time detector](../../../Rule30/LampStopQuintRailAlarm.lean)
- [Balance tests, including intervention at any stage](../../../Rule30/LampStopQuintRailBalance.lean)
- [Simulator](quint_rail.py) and [tests](../../../tests/python/general/test_lamp_stop_quint_rail.py)
