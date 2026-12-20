# A queue written into a pulse delay

A cyclic tag command reads one bit and erases it. If it was 1, the
command appends its own binary word to the queue. Either way, control
advances to the next command in a fixed cycle. A sweep consumes all
bits present at its start.

The current construction writes the entire output of one sweep into
the timing of a signal on one ordinary Rule 30 run. A small register
uses some of those bits in place. On a restricted family it reads the
first two **compacted** queue heads in order and generates the next
two append controls. Writing the newly requested appendants back into
a reusable queue is open.

## What is physically installed

A weighted input is a list of pairs `(k,b)`. The natural number
`k` determines a bank's size. The independent Boolean `b` selects one
of two 2472-site NAND plates. Every plate is already present at time
zero. Its phase depends only on the widths to its east. All other
initial cells are independent of the data. A fixed pulse enters from
the east. The following positions use the coordinate `j` moving right
by one site per tick, so the ordinary site at time `t` is `j+t`.

| Time after bank entry | Moving position from the entrance | Observation |
| ---: | ---: | --- |
| 905 | −1210 | Data bit |
| 1854 | −2472 | Complement |
| 3247 | −4341 | Fresh copy controlling the delay |
| 6467 + 415170 k + 3060 k (1−b) | −8649 − 555930 k | Entrance to next bank |

Each unit of weight uses 45 signed counting jobs. The difference
between the two arrival times is exactly 3060 ticks per unit. A
fixed launch and up to 33 extra zero-weight banks align the terminal
phase. Write `K` for the sum of the weights, `m` for the number of
banks including padding, and `D` for the sum of weights on false bits.
The terminal pulse reaches moving site 0 at

```text
A = 1876 + 6467 m + 415170 K
T = A + 3060 D
```

The weighted bank spans `8649 m + 555930 K` sites. The launcher uses
2521 more sites to the east. The register below occupies sites −12
through −1 initially. Both outer tails can be zero.

The theorem `arrives` in `TrackSpoolQuotientDelaySignal.lean` proves the complete
boundary history through contact. The `DelayImpact` module's
`reaction` theorem checks the causal role of the mark at 3247 on a
separate detector installation. Changing just that generated cell
gives the remaining timing and detector response of the opposite
input. No edit is part of normal operation.

## Three uses of the register

1. **Lengths.** For each original input bit, use the length of that
   command's appendant as its weight. The signed timing then accounts
   for every intermediate queue length. With the complemented input
   and a stationary receiver, `Tag.empty` proves exactly when the
   detector fires, over **all** times. It fires on one known date if
   and only if the queue is empty at the end of the first sweep.
   A machine that halts in a later sweep need not trigger it.
2. **Ordered payload.** Reserve one slot for each appendant, first bit
   least significant. For an all-zero nonempty appendant, add a final
   1 to distinguish emission from absence. Skipped slots stay zero.
   A slot starting at bit `s` has weight `2^s` times its packet's binary
   value. Set `b` to the complement of the input bit. Then `D` contains
   every emitted packet in order, with holes. `Order.snapshot` proves
   reconstruction of the entire resulting configuration from a single
   spatial sample at first contact. This is a mathematical reader. It
   still has to recover the number, split the slots and discard holes.
   In the worst case the width is exponential in the reserved length.
3. **Action on raw data.** During the wait the 12-cell register cycles
   every 1088 ticks. At contact its cells at physical sites `T−6`,
   `T−8`, `T−9`, `T−12` hold the low four bits of `D`, respectively.
   At time `T+8` the third bit appears at `T−1`, the second at `T`
   and the complement of the first at `T+2`. At `T+13` site `T+3`
   shows the second bit if the third was high, and the first otherwise.
   `Order.decision` verifies that overwriting the selector alone changes
   the selection. The same physical site at `T+15` holds the inverted
   fourth bit toggled by the conjunction of bits two and three.

There is also a **different** ordered receiver. `Order.Clear.empty`
puts the first-sweep emptiness flag at absolute site 696, date `A+1371`,
regardless of the actual delay. The bit can steer later commands.
That receiver consumes the delay. A mark on a specified date by itself
does not exclude marks at other times.

## Reading past holes

Suppose the first two appendants are both `1` and the later generated
output starts with `00`. Input bits `a` and `b` remain independent. Use
weights 3 and 11 for those inputs and scale all later ordered weights
by 16. The generated delay in units of 3060 ticks becomes

```text
3 a + 11 b + 16 × ordered suffix
```

The first two actual queue heads are `a OR b` and `a AND b`. Their
controls appear in four successive ticks on a single ray. A low
control requests that command's appendant.

| Input | Leading generated queue | Raw sites T−8 through T−5 at ticks T through T+3 |
| --- | --- | --- |
| 00 | 00… | 0 1 0 1 |
| 01 | 10… | 1 0 0 1 |
| 10 | 10… | 1 0 0 1 |
| 11 | 11… | 1 0 1 0 |

`Compact.source` identifies these marks with two cyclic tag transitions
including both command phases and the requested appendant words.
`Compact.feedback` proves that replacing the first head by `e` changes
the second to `e XOR a XOR b`. Replacing the second head at its later
date changes its own output independently. Thus the marks influence
one another. The register does **not** yet turn the two requests into
a new timing word for a further sweep.

## Run the experiment

From the repository root, build `orbit_fast` and use the full replay.

```sh
make orbit_fast
python -m research.track.spool.quotient_delay 1,0 --run
python -m research.track.spool.quotient_delay 1,1 --run
python -m unittest tests.python.track.test_track_spool_quotient_delay
```

The two rows have the same width and reach the register at ticks
601182 and 598122. Replay samples ordinary physical sites on the
whole orbit. It uses the selected accelerated backend when available.
The test also flips the single live mark on the faster run and checks
the slower run's final register and subsequent operations. The larger
ordered examples use exact local replay after contact and the Lean
composition theorem for transport.

```python
from research.track.spool import quotient_delay as q

rules = ["1", "1", "00", "10", "0", "101"]
word = "011011"
v = q.ordered(rules, word)
print(q.decode(rules, len(word), q.delay(v)))
c = q.compact(rules, word)
print(q.width(c), q.arrival(c))
```

`q.board(code)` returns the packed initial row with bit zero at site
−12. `q.signal(code)` returns the transmitter alone with bit zero at
the seam. `q.chunks(code)` streams the transmitter sections east to
west. For large weights, inspect `q.width` before materializing a row.
The CLI option `--write FILE` exports an increasing-site binary string.
