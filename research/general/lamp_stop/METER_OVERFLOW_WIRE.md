# A three-bit increment can start a second controller

The first [three-bit increment](../grid_revisit/VISIT_THREE.md)
now supplies a bit to a [five-state register](QUINT.md). That register
can generate a new instruction, execute it and use the result to
generate another instruction indefinitely. The three-bit register
continues to increment independently. Both run in the same Rule 30
evolution.

Only **three initial cells** vary across the eight choices of input.
All downstream commands and their operands can be installed before
choosing those three bits. No cell is edited during an ordinary run.

## Try two commands

From the repository root with `orbit_fast` and `hidden_tile_pin` built,
run the exact initial row through the simulator.

```sh
python -m research.general.lamp_stop.meter_overflow_wire 7 XOR:1 XOR:1 --reuse --scan
```

| Tick | What happens | Observed value |
|---:|---|---|
| 0 | Three literal inputs | 111 |
| 5 | Increment modulo eight | 000 |
| 29 | Overflow reaches a one-cell input to the second controller | 1 |
| 29, 59, 89, 119 | Five-state conversion | 4 → 2 → 3 → 1 |
| 161 | First generated instruction | 0 |
| 641 | Next controller bit | 0 |
| 683 | Second generated instruction | 1 |
| 1,163 | Final controller bit | 1 |
| 98,304 to 98,309 | Three increments again | 000 → 001 |
| 100,132 | Fixed 193-cell detector at sites −194 through −2 | fires |

The controller has a one-bit input `b` and a fresh operand `q` for
each command. At age 42 a raw cell contains `a = b XOR q`. Nearby
cells still hold `b`. The chosen Boolean table `g` physically acts
on that pair, giving `g(b, b XOR a)` at age 522. In an ordinary run
this is `g(b,q)`. For XOR the very instruction bit becomes the next
controller bit. All sixteen Boolean tables are available as four-bit
masks in input order 00, 01, 10, 11, least significant first.

Two optional interventions test which cells affect the result.
Both apply after sampling the indicated cell.

* Add `--flip-high` to toggle just the high output at tick 5.
  The conversion becomes 0 → 0 → 0 → 3. The two commands are now
  1 and 0. Three's next increment becomes 100 → 101.
* Add `--flip-command 0` to change just the first generated instruction
  at tick 161. Three still increments 000 → 001. The controller
  instead takes 1 → 1 → 0, changing the second instruction.

In either trial the detector stays silent at every tick. The
`--scan` option checks every tick through one beyond the scheduled
report. The proofs establish absence for the entire future, including
after the scan ends.

## Why the input fits

Use the [common first-increment receiver](METER_OVERFLOW.md) at a
translated position `j`. In this program its default polarity passes
overflow as a high cell, with `--mode high` selecting the high result
bit instead and `--invert` reversing either polarity. The corresponding
arrival time `d` is 29 or 30. At that instant a common block of
thirteen cells ends immediately west of `j`.

With the western cell encoded in bit zero, this block followed by
the arriving bit is either `0x0262` or `0x2262`. The former gives
the same ten-tick boundary as ordinary state zero. The latter is
already state four. Any nonempty five-state program can accept
these words. Three permutation commands `QQP` select state 3 for
zero and state 1 for one, exactly the input format for the next jobs.

For zero-based job number `i`, let `t = d + 90 + 522i` and
`p = j − 36 − 208i`. The raw input is at site `p − 4` at tick
`t`, the complemented operand is at `p − 72`, and the generated
instruction is at `p − 30` at tick `t + 42`. These moving readouts
are for inspection. A finite program has a separate, fixed local
detector of its final result.

## What is proved

* [Pin](../../../Rule30/LampStopMeterOverflowQuint.lean)
  proves the two single-cell inputs and their conversion.
* [Coupling](../../../Rule30/LampStopMeterOverflowWire.lean)
  proves that the three-bit register and the stream of jobs run
  together. A change of one generated instruction redirects the
  subsequent computation.
* [Feedback](../../../Rule30/LampStopMeterOverflowFeedback.lean)
  proves that toggling the high result changes **every** later
  instruction for the infinite XOR stream, for any operand sequence.
  Eventually periodic jobs give common periodic exteriors across
  all eight inputs.
* [Program](../../../Rule30/LampStopMeterOverflowProgram.lean)
  proves the exact all-time detector rule and both interventions for
  arbitrary finite jobs. The west is eventually checkerboard and
  the east has period 20.

The connection from Three to the controller uses the **first**
increment. Later increments continue, but the controller does not
send instructions back into Three. An infinite stream can reuse the
controller bit indefinitely. The stationary end detector belongs
to the finite version with a known program length. These results
leave unbounded writable storage and unscheduled halting open.
