# A countdown drives a physical gate and a fresh marker

An adder produces a carry. That bit steers the duration of a countdown. At a common visit, a cell reports whether the countdown is still active. Three ticks later the **same physical site** contains the output of a controlled XOR. A receiver transfers that output to another adder and the process can repeat.

```bash
python -m research.bobbin.relay.bobbin_relay_rail_twenty_three_pair_beat_return
python -m research.bobbin.relay.bobbin_relay_rail_twenty_three_pair_beat_return --flip 0
```

The first run uses 12,478 cells surrounded by blanks and the three instructions `2/0110 1/0111 3/1010`. The four digits are U, V, B and C. The leading positive integer is a delay parameter. Each incoming bit H is the preceding marker. The first H occupies site −9 at time zero.

| Stage | C′ tick | Site | UVBC | H | Carry | Active | C′ | Next H |
| ---: | ---: | ---: | --- | ---: | ---: | ---: | ---: | ---: |
| 0 | 2517 | −1386 | 0110 | 0 | 0 | 1 | 1 | 1 |
| 1 | 4437 | −2404 | 0111 | 1 | 1 | 0 | 1 | 1 |
| 2 | 7893 | −4318 | 1010 | 1 | 1 | 0 | 0 | 0 |

The second run is a separate diagnostic. Flipping C′ at tick 2517 just after reading it changes the final marker from 0 to 1. There are no changes during the first run. Both runs use the same compiler and initial row. The sampler receives just the delay parameters. It never sees the four operand bits or an expected result.

## The waiting register

```bash
python -m research.bobbin.relay.bobbin_relay_rail_twenty_three_pair_beat --direct 4 --register 110 --flip
python -m research.bobbin.relay.bobbin_relay_rail_twenty_three_pair_beat --inputs 110 --delay 2 --register 100
```

The register receives a countdown with `i` complete visits. Each visit consumes eight 12-tick pulses. A 20-ray header and the following four cells contain the plate and three operand pins B, D, C. With an initial cut at ray `n`, the pins are on rays `n+21` through `n+23`. On visit `j` from 0 through `i` inclusive, define

- `t = 96*j + 18`
- `x = 96*j − n − 2`
- `A = (j < i)`

At tick `t`, site `x` is A. At `t+3` the sites from `x+3` to `x`, in that order, are

```
A  B  (A XOR D)  C′

C′ = C XOR (B AND NOT (A XOR D))
```

When D is high the last cell is `C XOR (A AND B)`. Assigning only the earlier A cell to a chosen bit changes this last answer as specified by the same formula. That assignment test concerns C′ alone. The other cells after a diagnostic edit need not obey the ordinary four-cell formula.

The simple countdown uses `i` copies of the same 152-ray word after a 16-ray header. The adder variant computes `g = majority(H,U,V)` at tick 450, site −225, with the three waiting pins still independent. Write `m` for the positive delay parameter and `j = 10 + 8*m`. If g is high, the last visit is j. Otherwise it is `j+m`. The reader can sample visit j without knowing g. With D low the result is `C XOR (B AND g)`.

## Passing the answer onward

The receiver uses D high, so its ordinary answer at the common visit is `C XOR (B AND NOT g)`. At a chosen visit j, its prepared suffix can depend on j, B and C. It does not depend on the actual count i or the result. The low operand pins still have their literal values before the first visit. The full receiving strip beyond those pins can also encode B and C.

| Time from launch | Ray | Event |
| --- | --- | --- |
| `96*j+18` | `n+20` | Generated A |
| `96*j+21` | `n+23` | C′ |
| `96*j+120` | `n+178` | Marker containing C′ and exact continuation |
| `96*(j+2)` | `n+290` | Optional aligned marker and exact continuation |

Ray r at tick t is site `t−r`. The optional alignment makes it possible to observe both registers together. Whenever `j+2 ≤ i`, the original port at n still carries the three waiting operands and `i−j−2` active visits. At the same tick the new port holds C′ and can launch a further operation. The original register still follows its own recurrence on all remaining visits.

One complete aligned instruction consumes `1722+1216*m` rays and `1152+768*m` ticks. The compiler builds an arbitrary finite list using these totals and adds a 16-ray launch. It trims all unused western cells to blank. A second diagnostic allows a single assignment at the C′ cell and propagates that choice through every remaining stage. This diagnostic and the earlier A-to-C′ test are independent certificates.

## Proof and remaining work

The Lean files begin with `Rule30/BobbinRelayRailTwentyThreeParallelFieldPairBeat`.

- `Wire`, `Gate`, `Stock`, `Select` prove the per-visit read, intervention, literal inputs and adder-controlled duration.
- `Return`, `ReturnContact`, `ReturnRead`, `ReturnRun`, `ReturnPins`, `ReturnTwin` prove transfer, simultaneous registers and response to a C′ assignment.
- `ReturnAction`, `ReturnSequence`, `ReturnSequenceBoard`, `ReturnSequenceTrial` prove the finite chain, physical samples and a diagnostic on the actual Rule 30 row.

The physical handoff needs no reader to select a branch. The strip for each subsequent operation is prepared in advance. The live bit crossing between stages is one bit. Retained countdowns have a prescribed remaining evolution. Independent reuse of unbounded writable memory and an intrinsic halt alarm are open.
