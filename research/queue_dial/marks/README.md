# Two external counters from the two rightmost high cells

Every tick, observe the spacing of the two rightmost high cells.
An external finite control with three remembered spacings can execute
any two-counter program. It only compares and copies spacings. Two
marks persist and one is temporary. No travelling delay, timer, stored
row or table of offsets is required.

**The marks are unbounded memory.** The program counter, comparison
of distant positions and choice to copy a spacing all belong to the
observer. Rule 30 runs without intervention. The two rightmost highs
provide the events used by this algorithm. Their order alone is also
available from a simple sequence of powers of two. This gives a concrete
example of how an observation rule can carry the computational power.

## Encoding and physical observation

For input counter n take the isolated one on blanks, evolve for
`2^n` ticks and align the rightmost cell with any chosen site. This
gives a finite patch of length `2·2^n + 1` between blank exteriors.
[Seed](../../../Rule30/QueueDialMarksSeed.lean) proves the exact input
and its spacing for every integer translation.

Write `2^n+t = 2^i (2k+1)`. At ordinary tick t the spacing is dᵢ, where
d₀ = 1 and d₀ < d₁ < d₂ < …. These numbers describe which moving rays
are seen. The observer does not calculate them. It starts X at the first
observed spacing and Y at one. These represent counters n and zero.

## Instructions

Look only at subsequent ticks after each instruction begins.

* **Increment** — See the next two spacings strictly greater than the
  selected mark. Replace the mark with the smaller of these two.
* **Conditional decrement** — If the mark is one, take the zero exit
  on the next tick. Otherwise wait for two spacings at least as large
  as the mark. Replace it by the greatest spacing strictly between
  those two events. Take the positive exit.
* **Halt** — Arm the detector. Report on the first row, including
  the current row, with adjacent rightmost highs.

[Pulse](../../../Rule30/QueueDialMarksPulse.lean) proves that a weak
comparison against dᵢ passes every `2^i` ticks and a strict comparison
passes every `2^(i+1)`. Among two consecutive strict passes one spacing
is exactly dᵢ₊₁. Between two weak passes for a positive i, the largest
spacing is dᵢ₋₁, reached halfway through. [Rise](../../../Rule30/QueueDialMarksRise.lean)
and [Fall](../../../Rule30/QueueDialMarksFall.lean) prove both replacements
from arbitrary starting phases. The temporary mark is released at the
end of each instruction.

## How much the detector adds

[Path](../../../Rule30/QueueDialMarksPath.lean) identifies the positions
of both counters at each instruction, proves strict advance and excludes
any transition out of halt. [Alarm](../../../Rule30/QueueDialMarksAlarm.lean)
gives one report exactly on termination. The adjacent pair is present
every other tick even during an infinite computation. The external
gate determines which occurrence counts.

[Fixed](../../../Rule30/QueueDialMarksFixed.lean) selects the project's
[719-label interpreter](../../double_relay/bobbin_universal/).
Only n changes with the instance. The reduction covers Dudenhefner's
CM2 convention ([FSCD 2022, Definition 2 and Theorem 6](https://doi.org/10.4230/LIPIcs.FSCD.2022.16)).
That undecidability result is external to Lean. The literal patch size
for the compiled integer is prohibitive.

[Result](../../../Rule30/QueueDialMarksResult.lean) shows why remembering
a position matters. The compiled Example 3 with X = 1 halts. Its entire
future in moving coordinates is a suffix of the corresponding run with
X = 0, which never halts. Therefore no passive predicate of a moving
row, even one using its whole future, can replace the external controller
on all these compiled inputs. In particular no raw pattern appearing
anywhere can separate the two.

## Independent replay

```sh
lake build Rule30.QueueDialMarksResult
python3 -m unittest -v tests.python.queue_dial.test_queue_dial_marks
python3 -m research.queue_dial.marks.queue_dial_marks
```

The controller sees only the observed spacing. A separate two-counter
interpreter checks the states and dates. The native runner checks every
physical row in the demo. These examples use small direct counter inputs.

| Program | Initial X | Result | Checked rows |
|---|---:|---|---:|
| Transfer X to Y and back | 5 | Report at tick 449 with X = 5, Y = 0 | 450 |
| Example 3 | 0 | No report through tick 128 | 129 |
| Example 3 | 1 | Halt at 4, report at 5 | 6 |
| Fixed 719-label table, raw input | 7 | 19 instruction boundaries through tick 2048 | 2,049 |

The last run checks the fixed controller on a small integer. It does
not materialize the large compiled CM2 patch.
