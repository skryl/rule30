# A two-counter observer at the right edge

`Rule30.Two.Six.Rail.single_window` proves an equivalence for every finite
stored two-counter program and every input. The machine halts if and only
if some finite window starting at the moving rightmost one is accepted at
some ordinary Rule 30 tick. Both input tails are blank.

The observer gets one binary word read leftward. Its length is a window
size, and may be much smaller than the current support. It uses no left
edge, timestamp, initial configuration or external program. A window may
end in the middle of any field. Every acceptance is sound. At a halting
checkpoint every sufficiently wide window succeeds and those successes
repeat periodically.

The observer still performs external computation and has no uniform width
bound. The result leaves open an autonomous physical controller, a local
alarm and the desired universality theorem.

## Two uses of one prefix

The first ten cells ending at the rightmost one follow the single-marker
orbit. Six of these cells specify its phase modulo 64. Aligning them to
the marker takes at most 63 steps in the observer's moving frame.

Use the permanent lane of [DOUBLE_DEPTH.md](../../double/depth/README.md) below this
reference head. At a column that doubles the previous period, start the
cell at zero and double the reference period. At a column that preserves
the period, store one chosen bit. The impossibility of three consecutive
doublings under an even period gives a cost of at most three cells per bit.

The invariant key consists of the ROM and the first self-delimiting
record of [TWO_SIX_LOG.md](../log/README.md), including its terminator.
If the key has J bits, the compiler emits exactly 10+3(J+1) cells,
including any leading zero padding and a final one in an extra slot.
`Rail.Packed.identical` proves the packed evaluator and the abstract
encoder coincide.

* `Rail.Window.recovered` recovers the whole key from the first 10+3J
  current cells at every age, regardless of any cells outside the window.
  A shorter window cannot pass as a different valid source. The key has
  a prefix-free grammar.
* `Rail.time` and `Rail.probes` bound the future phase offsets needed to
  read J bits by less than 64·4^J ticks. These are simulated queries on
  the observed prefix. The bound is independent of age and may be
  exponential in input length. It measures phase, not runtime.
* The period-doubling positions remain usable as the live arithmetic
  tape. `Rail.loaded` and `Rail.first` align the raw initial record at the
  earliest match, before tick 2^J. The invariant key remains intact.

Every new digit thereafter uses the existing timed writer. The label and
low base-six digit select the instruction, branch and arithmetic mode.
Each arithmetic gate uses only neighboring digits and the common mode.
The growing log stores successive records on the same unedited orbit.
The reader uses the [backward cone](../pilot/README.md) to check relevant
prefixes and all labels. It stops immediately on a halting label.

## Early physical branch

`Rail.Early.announce` reads the current table, label, low digit and log end.
It waits for a display of the selected destination at that end. A label q
uses q+1 copies of 6. Below the largest label one extra 7 delimits the run.
No digit of the successor record is demanded. `Early.earliest` gives the
first aligned match and `Early.bound` proves positive progress.

`Early.emitted` proves the display is physically readable at that tick.
`Early.accepted` proves acceptance there if the destination is a halt.
This is a sufficient checkpoint. The proof does not assert it is the
first accepting tick on a halting orbit.

The following physical replays use the stored table with a decrement at
label 0, a nonzero exit back to 0, a zero exit to 1, and halt at label 1.
Each window was extracted by packed direct Rule 30 evolution and handed
to a fresh reader. The columns give the first displayed branch.

| Test | (X,Y) | Boot tick | Display tick | Label | Window | Accepted |
| --- | --- | ---: | ---: | ---: | ---: | --- |
| X | (0,0) | 1,016,622 | 13,861,678 | 1 | 73 | yes |
| Y | (0,0) | 1,972,606 | 3,283,326 | 1 | 73 | yes |
| X | (0,1) | 11,567,918 | 97,551,150 | 1 | 82 | yes |
| X | (1,0) | 5,374,766 | 78,775,086 | 0 | 82 | no |
| Y | (0,1) | 15,669,630 | 118,430,078 | 0 | 82 | no |
| Y | (1,0) | 4,233,598 | 90,216,830 | 1 | 82 | yes |

The last four rows have identical input length. They exercise both
directions of each test. A negative entry concerns that display only.
The corresponding machine can halt after another decrement instruction.

## Recurrence and a width obstruction

`Rail.recurring` characterizes halting by eventual periodic successes at
all sufficiently wide windows. The complete checkpoint uses the final
ray index j of the observed history and period 2^(j+1). Its spatial
bound is one plus the maximum of the invariant radius, the number of
completed steps and the distance to that ray. `Rail.extent_bound` gives
an explicit upper estimate. Early branch displays have analogous
periods from the shorter label prefix.

`Rail.unbounded` rules out a fixed moving strip for this installation.
One four-label program distinguishes (k,k+1) from (k+1,k). The inputs
have equal lengths and opposite halting answers. For every strip width
one can choose k so the entire temporal histories in that strip agree.
Even unlimited memory and an arbitrary function of that strip history
cannot distinguish the pair. This obstruction is specific to the
encoding and frame.

## Reproduce

```
lake build Rule30.TwoSixRailPacked
python3 -m unittest tests.python.two_six.test_two_six_rail
python3 -m research two_six_rail --operation decY
python3 -m research two_six_rail --operation decX --display --x 1 --max-rays 27
python3 -m research two_six_rail --operation decX --display --y 1 --max-rays 27
```

The Python backend uses exponential column storage and caps requests
at 24 rays by default. The last two examples explicitly raise that cap.
The ordinary tests compare the 52- and 76-cell seeds to Lean's evaluated
packed patches. They also cover a complete small invariant period, raw
arithmetic modes, truncated windows and an independently checked
two-label halt display.
