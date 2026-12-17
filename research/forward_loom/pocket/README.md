# Pocket · one column on four complete tag runs

Watch site **2** at every tick. It repeats `01111011111` until a
high goes missing. Two consecutive zeros also suffice. You can
start the detector at tick zero without knowing the row width,
when the computation should finish or any tag state.

| Input | First queue states | Cells installed | Release tick | Release site | First missing high |
| --- | --- | ---: | ---: | ---: | ---: |
| 00 | 00 → 0 → ε | 1,838 | 216 | 2,031 | 4,274 |
| 01 | 01 → 1 → 01 → 1 → 1 → … | 1,838 | 216 | 2,031 | never |
| 10 | 10 → 01 → 1 → ε | 29,153 | 3,784 | 32,906 | 69,592 |
| 11 | 11 → 11 → 101 → 01 → 1 → … | 29,153 | 3,784 | 32,906 | never |

The first empty queue halts. The three appendants are
`1`, `01` and the empty word ε. At each step consume the head.
If it was one, append the current appendant. Advance to the next
slot even on zero. Inputs ending in one reach the same repeating
phase-and-queue cycle, starting at slot 1 with queue `1`.
Slot 1 writes `01`, slot 2 consumes its zero and slot 0 writes
another `1`. The cycle takes three source commands. The Rule 30
oscillator takes eleven **ordinary ticks**. Their periods measure
different processes.

[Lean proves](../../../Rule30/ForwardLoomPocketWatch.lean) at every two-bit
input that the column stays exactly on this rhythm forever if and
only if the source never empties. This is a four-input
demonstration of the mechanism. For an unbounded family with a
nonregular promise, see [Spark](../spark_short/README.md).

## Follow the generated bit

The first one on input `10` writes another one. Here are the
actual empty-tape tests on the single evolving row. The empty
test moves to the right. The observer stays at site 2.

| Tick | Site | Slot | Queue | Empty bit |
| ---: | ---: | ---: | --- | ---: |
| 0 | 29,150 | 0 | 10 | 0 |
| 3,080 | 32,215 | 1 | 01 | 0 |
| 3,272 | 32,402 | 2 | 1 | 0 |
| 3,784 | 32,906 | 0 | ε | 1 |

The last one consumed at tick 3,272 was written during the run.
The next tap is the input to the release key. A wave travels
back to the observer. Sites 1 through 3 first read `000` at
tick 69,591. Site 2 completes `00` and loses a high at 69,592.
Sites −2 through 1 first read `0011` at 69,593.

The paired live input `11` has a low at the release appointment.
Its next actual launch after 3,080 is much later, at 216,136.
An appointment alone cannot certify a legal launch.
[The proof](../../../Rule30/ForwardLoomPocketRun.lean) checks true source
moves and identifies the terminal appointment as a legal
empty-tape read on the two halting inputs.

## Reproduce it

```sh
make preload_fast orbit_fast
python3 -m research forward_loom_pocket 10
python3 -m research forward_loom_pocket 11
python3 -m research forward_loom_pocket 10 --diagnostic
lake build Rule30.ForwardLoomPocketEdit
```

The native inverse scan and orbit runner select AVX-512 when
available. The replay checks every tick through 22 ticks after
the candidate loss. The infinite statements come from Lean.

## What the installer knows

[Calibration](../../../Rule30/ForwardLoomPocketInput.lean) uses one raw
period-eight Queue seed and a common advance of 3,238 strobes.
The first bit determines how much room to reserve for a possible
write. Both bits enter through the raw Queue launch. The program
is never executed by the installer. Its inverse step uses the
resulting upper bits, so the physical patch can depend on both
inputs. The [finite encoding](../../../Rule30/ForwardLoomPocketCode.lean)
starts at site 9, with one fixed 143-cell west period and zero
east background. The [simulation](../../../Rule30/ForwardLoomPocketSimulation.lean)
uses positive durations between every pair of successive launches.

The diagnostic run changes exactly the release cell after sampling.
On a halting input this restores the oscillator forever. On a live
input it forces the expected loss. [Both statements](../../../Rule30/ForwardLoomPocketEdit.lean)
allow arbitrary replacement of every cell strictly east of that
bit at contact, keeping the west unchanged. The edit tests
causality and plays no role in an ordinary run.

An arbitrary tag program can exhaust at an unknown command or
continue indefinitely. Pocket has only two candidate release
ticks. Extending the construction to unscheduled exhaustion
remains open.
