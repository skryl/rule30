# A computed bit becomes a moving register's next instruction

Four individual cells hold the inputs C, A, P and Q. At one end of a
strip, a Rule 30 register repeatedly changes its command according to A.
At the other end, a second register heads left, carrying P and Q. When
it reaches the first register's data, **the computed bit becomes its
instruction**. The result is sensitive to every write along the way.

The number of writes, the travel time and the number of independent
strips are all parameters. The complete initial row has zeros outside
a finite patch. No cell is changed during the ordinary run.

[Replay the experiment](crossing.py) · [Read the Lean proof](../../../Rule30/Crossing/Array.lean) ·
[Try data-dependent timing](../addressing/README.md) · [Try the growing scan](../sweep/README.md)

## Watch one crossing

```sh
python3 -m research crossing 1001 --delay 1 --walk
```

Read `1001` as C = 1, A = 0, P = 0 and Q = 1. The first two bits belong
to the writing register. The last two belong to the moving receiver.
The delay parameter is 1, so three writes occur before the receiver
gets there.

| Tick | Site | Cells | Event |
| ---: | ---: | --- | --- |
| 0 | −78 | `101110 01101` | Source reads mode 1 |
| 4 | −74 | `01100` | First write gives 0 |
| 16 | −62 | `001110 01101` | Source reads that 0 |
| 20 | −58 | `11100` | Second write gives 1 |
| 32 | −46 | `101110 01101` | Source reads that 1 |
| 36 | −42 | `01100` | Third write gives 0 |
| 48 | −30 | `001110 11101` | Receiver reads mode 0 |
| 52 | −26 | `01101` | Receiver has flipped its low bit |

At tick 48 the receiver starts six sites to the right of the command,
at −24. Its low bit is 1 by this point because it executed an earlier
command controlled by A. Each row of the table lists the leftmost
physical site of the cells shown.

The second write can be tested directly. Change only the bit at tick
20, site −58, to 0 in a diagnostic run.

```sh
python3 -m research crossing 1001 --delay 1 --flip 0 1
```

The third write is now 1. At tick 48, the receiver gets `101110 11101`.
Only its command mode differs. At tick 52 it gives `11101`. The same
test works for any of the writes, any delay and all sixteen input words.

## How it works

The [two-bit register](../../moving/overview/README.md) reads the six cells `C01110` beside
its five cells `X110Y`. After four ticks the register starts two sites
farther left. Its new values are X XOR NOT C and Y XOR NOT X.

For a nonnegative integer r, place the receiver at 0. The four free
input cells go at the following sites.

| Cell | Initial site | Role |
| --- | ---: | --- |
| C | −48r−30 | Initial command |
| A | −48r−24 | Source data and the receiver's penultimate command |
| P | 0 | Receiver low input |
| Q | 4 | Receiver high input |

The remaining cells in this strip repeat `1110`, with the first 1 at
positions divisible by four. Use width 48r+36 and repeat the layout
to the left for more strips. Outside the resulting patch put zeros.
The data in each strip can be set independently.

Call the source's initial command site j. At tick t its signal is at
physical site j+t. Every 16 ticks a register with low input A and high
input 1 reads this signal. It executes the current mode and writes
its low result four ticks later.

* The first mode is C.
* Each subsequent mode is the previous mode XOR NOT A.
* A = 0 alternates the mode. A = 1 preserves it.
* After 2r+1 writes the last mode is D = A XOR NOT C.

The receiver simultaneously moves two sites left every four ticks. Its
first 8r+3 commands have mode 1. The next has mode A. At tick 32r+16,
the receiver has reached j+t+6, and the six cells to its left encode
mode D. Its inputs at this instant are P XOR NOT A and Q. Four ticks
later its outputs are P XOR NOT C and Q XOR P XOR A.

## Why the commands survive

Use y = x−t for a site moving right one position per tick. In these
coordinates a Rule 30 update reads only y, y+1 and y+2. Its first
argument is combined by XOR. A difference at the rightmost changed
site therefore stays on that same ray forever. This explains why
changing just one computed low bit can affect a later mode without
changing anything to its right.

The proof first checks the 16-tick source update on a periodic reference
background. The approaching receiver has different data from that
background. The last two cells to its left could in principle detect
those data on a four-tick turn. A finite Rule 30 calculation shows that
the command separators block both dependencies. Induction keeps the
reference calculation valid until the receiver reaches the stored mode.

Any finite collection of strips returns to its original state in the
right-moving frame. A sufficient common period is 2 raised to the number
of cells in the patch. The guarantee follows by doubling the period at
most once per additional cell, starting at the blank right tail.
An actual return can be much shorter. With `1001` and delay zero, the
36-cell patch returns after 131,072 ticks.

```sh
python3 -m research crossing 1001 --cycles 2
python3 -m research crossing 1001 0111 0100 --delay 2 --verify
python3 -m unittest discover -s tests -p test_crossing.py -v
lake build Rule30.Crossing
```

The replay searches for short returns when more than one cycle is
requested. It never resets the row. The tests also compare the packed
simulation to an independent, site-by-site calculation.

## Scope of the result

These strips supply arbitrarily many separately initialized channels
and an arbitrarily long sequence of physical writes and reads per
channel. Each finite array has a predetermined width and schedule.
The [selector extension](../addressing/README.md) adds a data-dependent encounter
time on one command ray. This construction alone does not supply an unbounded writable tape on a
single run or establish Turing universality.

The Lean statements are in `Rule30.PhaseReader.Memory`.

| Theorem | Guarantee |
| --- | --- |
| `layout`, `blank`, `parallel` | Direct input cells, finite patch and independent channels |
| `instruction`, `approaching` | Commands and receiver inputs throughout the walk |
| `source_series`, `compute_series` | Every source command and its computed low output |
| `received`, `consumed` | Exact command presented to the receiver and its result |
| `signal`, `clock_bound` | Physical samples for every repetition, with time for the full walk |
| `intervene`, `after_edit` | A one-cell change to any write reverses the receiver's mode and low output |
