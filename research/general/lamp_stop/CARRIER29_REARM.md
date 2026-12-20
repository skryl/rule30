# A generated flag becomes the next count

On a single Rule 30 orbit, a count H can be increased, queried, destructively tested and used again. The test accepts every natural H and outputs a new count of zero or one. It can be followed by any finite list of further operations, with no pause, row replacement or runtime input. The input prefix is a list of independent 715-site literals on the [ordinary counter](CARRIER29_COUNTER.md).

| Command | Register after the command | Rays | Nominal ticks |
|---|---|---:|---:|
| 0, 1 | H + the literal bit b | 715 | 488 |
| a, b | H unchanged, query against literal 0 or 1 | 1,008 | 718 |
| P | 1 if H is positive, else 0 | 951 | 687 |
| Z | 1 if H is zero, else 0 | 586 | 402 |

Every instruction starts with 29H ticks of clock at its entrance followed by the four-trit marker 2121. At the next instruction's nominal start the new count appears in exactly the same encoding. A long delay need never run out before a test. The receiver distinguishes the immediate marker from one complete quiet cycle, then generates a replacement marker at the next port. For example, `1Z` forces zero, while `0Z` implements logical negation on a binary register. An add of b followed by Z computes NOR of the old nonzero flag and b.

## How the physical timing works

The first port is at ray `2 + 715m`, nominal tick `6 + 488m` for m input bits. Ray n at time t is site t − n. From any nominal start, the first high at ray n − 1 among samples at offsets 0, 29, 58, … occurs at 29H. These samples merely diagnose the register. The next instruction runs autonomously.

* A query at offset 29u with u ≤ H gives all [16 Boolean taps](CARRIER29_FAN.md) with arguments `u = H` and its payload. The 1,008-ray version preserves H. The [table construction](CARRIER29_INDEX.md) uses these taps to select one of many literal bits at a stationary pair.
* Each add generates a nonzero flag on ray n + 230 at age 156. Its value is `(H > 0) OR b`. The following P or Z re-encodes this value or its complement as the new count. When the flag is zero, raising just this physical cell gives the other output count with the same following program still available.
* A test has two sections. Z takes 115 then 287 ticks and P takes 251 then 436. Each section has its own open-input certificate. They give a common output prefix and a full next marker for both possible controls, independent of the unconstrained trits beyond the required input.
* Before loading, the installer rewinds the western suffix through each common prefix. Only the program and the input length participate. Changing a count literal leaves the whole western command strip identical. Changing a command can require re-encoding other parts of the strip. The setup uses a polynomial-time inverse calculation and makes no claim of a constant-depth reduction for the script itself.

The board is finite with fixed exteriors, blank to the west and period 35 to the east. Nominal time and spatial width are linear in the input and program lengths. The delay is unary. Both tests forget the old magnitude, and the sequence of commands is finite and supplied beforehand. Converting a selected table entry at an arbitrary index into another physical address while preserving the untouched count remains open.

## Replay and single-site intervention

```sh
python -m research.general.lamp_stop.carrier29_rearm 1011 PZ0Zb1Pa --raise-at 2
python -m unittest tests.python.general.test_lamp_stop_carrier29_rearm
```

| Run | Enter | P | Z | 0 | Z | b | 1 | P | a |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Ordinary | 3 | 1 | 0 | 0 | 1 | 1 | 2 | 1 | 1 |
| Flag raised | 3 | 1 | 0 | 1 | 0 | 0 | 1 | 1 | 1 |

The intervention occurs after sampling the generated flag inside command 2. The b query sees opposite states. Its sixteen raw bits change from `0000111100001111` to `0000000011111111`. Both branches later contain positive counts and the last P brings them back to the same state. All registers and patches in the replay are measured from Rule 30. The independent reference evaluator is checked after sampling.

## Lean proofs

* [Pulse definitions](../../../Rule30/LampStopCarrier29Rearm.lean) and [Z](../../../Rule30/LampStopCarrier29RearmZero.lean) / [P](../../../Rule30/LampStopCarrier29RearmPositive.lean) certificates
* [Western preparation](../../../Rule30/LampStopCarrier29RearmLoad.lean) and [the destructive test](../../../Rule30/LampStopCarrier29RearmRun.lean)
* [Arbitrary scripts](../../../Rule30/LampStopCarrier29RearmScript.lean), [finite boards and output times](../../../Rule30/LampStopCarrier29RearmBoard.lean) and [causal reuse of the generated flag](../../../Rule30/LampStopCarrier29RearmEdit.lean)

The [three-entry lookup](CARRIER29_SELECT.md) extends these commands with E and S. The [finite trace theorem](../../../Rule30/LampStopCarrier29RearmTrace.lean) carries a generated add-zero edit through every subsequent command in the original instruction set, on the row with the fixed exteriors.
