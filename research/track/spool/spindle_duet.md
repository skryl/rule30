# Two generated letters control an eight-rule command

`Duet.toggled` starts five pairs of literal letters on a single Rule 30
row. After any chosen number of 18-tick clock cycles, a NAND junction
turns each pair into one input of the existing [eight-rule decoder](spindle_burst.md).
One generated Rule 30 site in the middle pair controls whether the full
command returns the one-letter word `0` or an arbitrary binary word `P`.

## Try it

From the repository root, compare these two runs.

```sh
python -m research.track.spool.spindle_duet 11111 11111 101 4
python -m research.track.spool.spindle_duet 11111 11111 101 4 --edit 2
python -m unittest tests.python.track.test_track_spool_spindle_duet
```

The two arguments `11111` are the west and east operands of five independent
lanes. The next arguments are rule 5's binary payload and the clock count.
With `orbit_fast` installed the replay automatically uses its fastest
available backend. The tests include AVX-512 replay when available and
compare the sampled tapes against independent individual tag pops.

The first run uses ordinary Rule 30 throughout. The second is a causal
test. Immediately after recording the tick-75 east markers, it flips
one cell at lane 2, then continues with ordinary Rule 30. No other cell
changes at that time. Here are the resulting observations.

| Stage | First run | One-cell edit |
| --- | --- | --- |
| Four clock cycles | Every pair returns to `11` | Identical |
| Tick 75 marker at lane 2 | `1` | `1` before edit |
| Tick 87 X letters from NAND | `00000` | `00100` |
| First thinning | `000` | `010` |
| High branch, after its read pass | `0` | `101` |
| Final raw X tape, phase zero | `10000000` | `010000001000000001000000` |

The X tapes are literal eight-cell records in tag order. The observer
gathers valid X and Y records at fixed addresses, as in [Burst](spindle_burst.md).
It makes no changes to the run and never selects a new instruction.

## Physical operation

In ordinary west-to-east site order, each initial X byte has its single
high at offset 6 for true or 7 for false. A pair uses two adjacent bytes.
For any other cells to its east and the prescribed common stock to its
west, the junction has the following behavior.

```text
time          ordinary site of west byte        result
0             j                                 X(a), X(b)
18            j − 12                            X(a), X(a AND NOT b)
18k           j − 12k                           X(a), X(v)
18k + 3       j − 12k + 11                      v at one site
18k + 15      j − 12k − 5                       X(NAND(a, v))
```

If `a=1` the east letter alternates. If `a=0` the east letter clears
on the first cycle and stays clear. Each 18-tick transformation consumes
30 cells in the moving frame. Its stock for unbounded repetition is
independent of both operands. `Duet.forever` and `Duet.periodic` prove
the clock can run indefinitely on an ultimately periodic west tail.
The executable recurrence first repeats its 36-bit stock state after a
109,917-cell stem and a 57,946-cell period. The Lean theorem proves
existence with a total bound of 2³⁶. The numerical split comes from
the replay. This oscillator moves west by 12 sites per cycle.

A separate finite stock schedules exactly `k` clocks, the 15-tick NAND,
then the preinstalled [Reel](spindle_reel.md) continuation. In the bank
the pitch is `24n + 39(|P|+1) + 39(m+k+1) + 8`, with thinning depth
`n` and continuation budget `m`. Each operand is installed by changing
only two adjacent sites in its own byte. Program stock, padding and
sample addresses are independent of the pair values.

## What is proved

All module names below have the prefix `Rule30.TrackSpoolSpindleDuet`.

| Module suffix | Lean result |
| --- | --- |
| `Loop`, `Periodic` | Literal pair returned after every cycle, including indefinite operation on fixed periodic stock |
| `Cause`, `Drive` | The single east site controls the complete short or long high write, Z return and next Y write |
| `Bank`, `Source` | All junctions feed the full decoder. A single generated-site edit changes precisely the intended NAND operand. The other decoded inputs and continuation stocks are intact |
| `Witness` | `toggled` gives the five-pair branch for every payload, clock count and continuation plan |
| `Rank`, `Fixed` | On the original compiler's input domain, the generated word drives both [Rank commands](spindle_rank.md). `Duet.Fixed.two` gives their 96 epochs and complete phase/tape configurations |

The clock and the command decoder have different guarantees. The clock
can repeat forever with two bits of state. The command bank still uses
a finite, predetermined schedule. The junction consumes two **adjacent**
letters. It does not yet bring outputs of two arbitrarily distant banks
back together. The fixed-source halting equivalence concerns the abstract
cyclic tag machine. No all-time physical halt detector or universal
iteration follows from these results.
