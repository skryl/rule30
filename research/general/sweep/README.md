# A growing scan and a command read back by a moving register

Start with the same repeating `1110` background on both sides. Put the
first 1 of a repeat at position 0, then change that one cell to 0.

A two-bit register runs to the left. At ticks 8, 16, 32, 64 and every
subsequent doubling, another copy of the register starts at physical
position equal to the tick number. Each copy walks through words that
the original register already consumed in the frame of the incoming
tape. Its first changed word marks a distance from the start of that
tape. These distances increase strictly and have no upper bound.

## A specific crossing

The command is `C01110`. The register beside it is `X110Y`. Four ticks
later the register starts two sites farther left. The new X is X XOR
NOT C. The new Y is Y XOR NOT X. All of these bits are ordinary Rule 30
cells. The simulation uses no logical instruction interpreter.

At tick 4096 the new copy starts with X = 0 and Y = 1. It completes
three normal instructions and then reads a mode changed by an earlier
operation. A source register, initially `11101`, also executes a command
at tick 4100. Its computed low bit controls the moving copy.

| Tick | First physical site | Observed cells | Event |
| ---: | ---: | --- | --- |
| 4096 | 4090 | `101110 01101` | The copy starts at 4096 |
| 4100 | 4076 | `001110 11101` | Source register executes a flip |
| 4100 | 4088 | `101110 01100` | Copy reads a normal command |
| 4104 | 4080 | `01101` | Source X is now 0 |
| 4104 | 4086 | `101110 01101` | Copy reads its last normal command |
| 4108 | 4084 | `001110 01100` | Copy encounters the changed mode |
| 4112 | 4088 | `11101` | Copy has flipped X to 1 |

In a diagnostic copy only, change the output at tick 4104, site 4080,
from 0 to 1. At tick 4108 the command becomes `101110`. Everything to
its right stays unchanged. At tick 4112 the low bit is now 0. Lean
checks the five physical measurements in `example_feedback`, including
the 4096-tick computation in the kernel.

## Why the separation increases forever

Write y = x − t for the coordinate of physical site x at tick t. A
Rule 30 step in this frame reads y, y+1 and y+2. If two rows differ at
y and agree everywhere to its right, the difference remains at y for
all future times. Their suffixes to the right still agree. This follows
from XOR in the left argument of Rule 30.

Write P = 8 × 2ⁿ. The background comes back after P steps. Compare
the active initial row to its row at P, both in y coordinates. They
agree for y > 0. The original moving register still has X = 0 at
y = −3P/2. The initial value there was 1, so a rightmost difference
exists. Call its coordinate j and write D = −j. The rightmost difference
property now holds between **any** two snapshots P steps apart.

After two such intervals the cell at j has toggled twice and everything
to its right has returned. The rightmost difference at 2P therefore lies
strictly farther left. Checking P = 8 gives D = 4. Thus n+4 ≤ D ≤ 3P/2.

At P+4k the secondary register starts at x = P−2k, which is y = −6k.
It agrees with the initial register's kth step everywhere strictly
to the right of j. Consequently there are K = floor((D−1)/6) complete
unchanged commands. At the next command, the rightmost changed bit
is at index q = 6(K+1)−D counting from zero. The exact distance can
therefore be decoded as 6(K+1)−q. The next launch comes strictly after
this read.

The first changed bit can be a separator. Only q = 0 guarantees the
entire altered word is a well-formed flip command for this particular
copy. At tick 4096, D = 24 and q = 0.

## A valid altered command for every sufficiently late launch

For D ≥ 23 set r = 2((j−2) mod 4). At tick P+r, sites y = j through
j+10 form `001110 11101`. Four ticks later the source X at y = j is 0.
If it alone is changed, the rightmost altered bit encountered by the
copy is restored to the background value.

A second way of reading the same pulse always ends on the mode cell.
Let m = floor((D−23)/12). Start at tick P+r and at y = j+12m+6,
one of the twelve offsets −28 through −17. This register starts with
X = Y = 1, so it looks just like a piece of the background.
It walks left for 2m ordinary commands and then encounters the changed
mode at y = j. The number of ordinary commands grows without bound.
For m ≥ 1, flipping only the earlier computed low bit switches the final
command and its result. All these reads finish before the next launch.

These are measurements on one fixed autonomous orbit. The times and
positions to measure are chosen externally. The construction gives no
internal mechanism for scheduling a scan based on the result of another
scan. Its increasing distance alone supplies neither an arbitrary
writable tape nor a universality proof.

## Other verified properties

* `PhaseReader.simultaneous`, `commands` and `executed` give a sparse set
  of spatial addresses on this orbit. Every finite control vector appears
  at arbitrarily late common times, and each corresponding command is
  executed within ten more ticks. The vector selects the observation time.
  The sufficient address spacing grows extremely quickly.
* `Recode.rewrite` is a separate construction with a blank right tail and
  arbitrary left side. The eleven cells `C01110 X110Y` return after 32
  ticks and a shift of 32 sites. X and Y are unchanged, and the mode is
  C XOR (X AND Y). The next command reads that rewritten mode.

## Replay

```sh
python3 -m research sweep --last 17
python3 -m unittest discover -s tests -p test_sweep.py -v
```

The Python simulator uses a packed strip and the two exact periodic
guard bits required on the right at each tick. There is no wrapped
boundary. The test suite also recomputes the crossing using the entire
4096-tick dependency interval.

| Lean file | Main statements |
| --- | --- |
| Phases.lean | `clock`, `single`, `leftward`, `simultaneous`, `executed`, `feedback` |
| Sweep.lean | `increasing_length`, `reader`, `intact`, `hit`, `changed`, `corrected`, `reprogram` |
| Lanes.lean | `approach`, `lanes`, `long_walk`, `no_overlap`, `transfer` |
| Sample.lean | `example_site`, `example_feedback` |
| Recode.lean | `rewrite`, `readout` |
