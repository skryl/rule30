# Counting earlier register values

A finite program can now read a computed bit, add a signed contribution
to a running total, and independently update the bit. A physical bank
receives the full total at the end. Seven ticks later one cell tells
whether the sum is nonzero modulo four.

The [register](UNARY.md) has its usual four operations. Each slot also
has a count-enable bit. Initially the running balance K is zero and
the register d is NOT ((A OR B) AND C).

| Enable | Current d | Change in K |
| --- | --- | --- |
| 0 | Either | 0 |
| 1 | 0 | −1 |
| 1 | 1 | +1 |

The selected H, N, 0 or 1 operation then updates d. Even a clear
or set leaves the contribution of the previous d in the balance.
There is no fixed maximum magnitude as the program length grows.

## Example

Use A = 1, B = 0, C = 1, program `NHN0`, enable mask `1110`,
and initial residue zero.

| Completed operations | Tick | Physical site | Register | Balance |
| --- | --- | --- | --- | --- |
| None | 1909 | −503 | 0 | 0 |
| N | 11203 | −3563 | 1 | −1 |
| NH | 20429 | −6691 | 1 | 0 |
| NHN | 29655 | −9819 | 0 | 1 |
| NHN0 | 38915 | −12913 | 0 | 1 |

The terminal pulse reaches the counter at tick 42,157.
Its complete western record then agrees with bank phase 1258.
The three output cells at tick 42,164 read `100`. The first says
the residue is nonzero, the second is its high bit, and the third
is its inverted low bit.

A separate experiment flips just the register cell after the first
N. The balance ends at −3 despite the same final register value.
The low two digits agree because the balances differ by four.
The bank records are distinct, with phases 1258 and 1262.
The [causal proof](../../../Rule30/HiddenFollowTallyControl.lean)
allows a single reassignment after any prefix and proves the
resulting terminal passage time for the remaining program.

## How the signed writes work

Each 12,354-cell slot has two halves. Each half contains two
standard read sections followed by a [unary plate](UNARY.md).
The second read in a half sees the complement of the first.
It gets there after 871 ticks from a one or 905 ticks from
a zero. The unary transition then takes 3742 ticks in either
case.

With counting disabled, the first plate holds the complemented
bit. The second half thus pays the other duration, and together
the two halves always take 9260 ticks. With counting enabled,
the first plate inverts the complement, restoring d. The
second half repeats the same duration. The total then equals
9260 − 34 times the signed contribution. The last plate
compensates for the intermediate inversion so the requested
register operation is unchanged.

After n slots the [orbit proof](../../../Rule30/HiddenFollowTallyOrbit.lean)
locates the next raw register reading at tick
1909 + 9260 n − 34 K on ray −2412 − 12354 n. Ray j is physical
site j + t at tick t. The installer never calculates K.
The variable observation time means tracing the intermediate
readings requires following the computation.

## A physical receiver

One final section sends the same low pulse on both register
branches, reaching ray −6720 − 12354 n at tick
5151 + 9260 n − 34 K. All earlier effective pairs on this
ray match its known clock.

The western counter from the [grid experiments](../../general/grid_revisit/PHASE.md)
starts with a preload determined only by n and an initial residue
a from 0 through 3. Both exterior tails can be zero. The
[bank proof](../../../Rule30/HiddenFollowTallyBank.lean) shows that
the whole western half-line at contact equals the reference at phase

```
155 + 276 n − a − K
```

At fixed n and a, different signed totals have different physical
records. The low digits of this same record encode the bitwise
complement of a + K modulo four. The pulse [consumes both
digits](../../../Rule30/HiddenFollowTallyLow.lean) and produces the
nonzero test in seven Rule 30 steps.

The unbounded quantity accumulates as a delay. The receiver
reads it at the end. Earlier instructions can read the one-bit
register, but lack a branch on the current signed balance.
The nonzero test covers the low two digits. In particular it
cannot tell zero from four. Its observation is timed relative
to the terminal pulse on a moving ray, so it supplies no fixed
all-time halt alarm.

## Replay

```sh
make orbit_fast
python -m research.hidden_tile.follow.hidden_tile_follow_tally 1 0 1 NHN0 1110 --check-bank
python -m research.hidden_tile.follow.hidden_tile_follow_tally 1 0 1 NHN0 1110 --flip 1 --check-bank
python -m unittest discover -s tests/python/hidden_tile -p 'test_hidden_tile_follow_tally.py'
```

The accelerated replay samples all possible terminal dates for
the program length and finds the first departure from the idle
clock. It cross-checks that date against the actual register
cells. The optional bank check compares every bit of the expected
nonblank interval with an independently evolved idle counter.
